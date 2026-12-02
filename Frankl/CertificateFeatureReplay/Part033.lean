import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part033
import Frankl.CertificateFeatureReplay.Part031
import Frankl.CertificateActiveSets.Part021
import Frankl.CertificateActiveSets.Part022
import Frankl.CertificateActiveSets.Part023
import Frankl.CertificateActiveSets.Part024
import Frankl.CertificateActiveSets.Part025
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part011
import Frankl.CertificateDerivativeRegions.Part012
import Frankl.CertificateDerivativeRegions.Part013
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1056_0_0j0 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_0_0v (by simp) n1056_0_0t0
private theorem n1056_0_0j1 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_0_0v (by simp) n1056_0_0t1
private theorem n1056_0_0j2 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_0_0v (by simp) n1056_0_0t2
private theorem n1056_0_0j3 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_0_0v (by simp) n1056_0_0t3
private theorem n1056_0_0j9 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_0_0v (by simp) n1056_0_0t9
private theorem n1056_1_0j5 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨2369,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_1_0v (by simp) n1056_1_0t5
private theorem n1056_2_0j6 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨7,16,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes87) n1056_2_0v (fun _ => activeSpan87) n1056_2_0t6
private theorem n1056_9_0j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨19763954047,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_9_0v (by simp) n1056_9_0t7
private theorem n1056_9_0j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨19763954047,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_9_0v (by simp) n1056_9_0t8
private theorem n1056_9_0j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨19763954047,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_9_0v (by simp) n1056_9_0t10
private theorem n1056_9_1j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨19763954047,45298483200,by decide,by decide⟩ : ℚ) (⟨91501613,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_9_1v (by simp) n1056_9_1t7
private theorem n1056_9_1j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨19763954047,45298483200,by decide,by decide⟩ : ℚ) (⟨91501613,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_9_1v (by simp) n1056_9_1t8
private theorem n1056_9_1j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨19763954047,45298483200,by decide,by decide⟩ : ℚ) (⟨91501613,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_9_1v (by simp) n1056_9_1t10
private theorem n1056_8_0j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨91501613,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_9_0j7 n1056_9_1j7
private theorem n1056_8_0j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨91501613,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_9_0j8 n1056_9_1j8
private theorem n1056_8_0j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨91501613,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_9_0j10 n1056_9_1j10
private theorem n1056_8_1j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨91501613,209715200,by decide,by decide⟩ : ℚ) (⟨308830303,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_1v (by simp) n1056_8_1t7
private theorem n1056_8_1j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨91501613,209715200,by decide,by decide⟩ : ℚ) (⟨308830303,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_1v (by simp) n1056_8_1t8
private theorem n1056_8_1j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨91501613,209715200,by decide,by decide⟩ : ℚ) (⟨308830303,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_1v (by simp) n1056_8_1t10
private theorem n1056_7_0j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨308830303,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_8_0j7 n1056_8_1j7
private theorem n1056_7_0j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨308830303,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_8_0j8 n1056_8_1j8
private theorem n1056_7_0j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨308830303,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_8_0j10 n1056_8_1j10
private theorem n1056_8_2j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨308830303,707788800,by decide,by decide⟩ : ℚ) (⟨2470741669,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_2v (by simp) n1056_8_2t7
private theorem n1056_8_2j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨308830303,707788800,by decide,by decide⟩ : ℚ) (⟨2470741669,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_2v (by simp) n1056_8_2t8
private theorem n1056_8_2j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨308830303,707788800,by decide,by decide⟩ : ℚ) (⟨2470741669,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_2v (by simp) n1056_8_2t10
private theorem n1056_8_3j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2470741669,5662310400,by decide,by decide⟩ : ℚ) (⟨285977,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_3v (by simp) n1056_8_3t7
private theorem n1056_8_3j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2470741669,5662310400,by decide,by decide⟩ : ℚ) (⟨285977,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_3v (by simp) n1056_8_3t8
private theorem n1056_8_3j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2470741669,5662310400,by decide,by decide⟩ : ℚ) (⟨285977,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_3v (by simp) n1056_8_3t10
private theorem n1056_7_1j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨308830303,707788800,by decide,by decide⟩ : ℚ) (⟨285977,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_8_2j7 n1056_8_3j7
private theorem n1056_7_1j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨308830303,707788800,by decide,by decide⟩ : ℚ) (⟨285977,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_8_2j8 n1056_8_3j8
private theorem n1056_7_1j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨308830303,707788800,by decide,by decide⟩ : ℚ) (⟨285977,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_8_2j10 n1056_8_3j10
private theorem n1056_6_0j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨285977,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_7_0j7 n1056_7_1j7
private theorem n1056_6_0j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨285977,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_7_0j8 n1056_7_1j8
private theorem n1056_6_0j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨285977,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_7_0j10 n1056_7_1j10
private theorem n1056_7_2j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨285977,655360,by decide,by decide⟩ : ℚ) (⟨308880197,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_7_2v (by simp) n1056_7_2t7
private theorem n1056_7_2j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨285977,655360,by decide,by decide⟩ : ℚ) (⟨308880197,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_7_2v (by simp) n1056_7_2t8
private theorem n1056_7_2j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨285977,655360,by decide,by decide⟩ : ℚ) (⟨308880197,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_7_2v (by simp) n1056_7_2t10
private theorem n1056_7_3j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨308880197,707788800,by decide,by decide⟩ : ℚ) (⟨4826647,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_7_3v (by simp) n1056_7_3t7
private theorem n1056_7_3j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨308880197,707788800,by decide,by decide⟩ : ℚ) (⟨4826647,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_7_3v (by simp) n1056_7_3t8
private theorem n1056_7_3j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨308880197,707788800,by decide,by decide⟩ : ℚ) (⟨4826647,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_7_3v (by simp) n1056_7_3t10
private theorem n1056_6_1j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨285977,655360,by decide,by decide⟩ : ℚ) (⟨4826647,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_7_2j7 n1056_7_3j7
private theorem n1056_6_1j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨285977,655360,by decide,by decide⟩ : ℚ) (⟨4826647,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_7_2j8 n1056_7_3j8
private theorem n1056_6_1j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨285977,655360,by decide,by decide⟩ : ℚ) (⟨4826647,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_7_2j10 n1056_7_3j10
private theorem n1056_5_0j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨4826647,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_6_0j7 n1056_6_1j7
private theorem n1056_5_0j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨4826647,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_6_0j8 n1056_6_1j8
private theorem n1056_5_0j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨4826647,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_6_0j10 n1056_6_1j10
private theorem n1056_6_2j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨4826647,11059200,by decide,by decide⟩ : ℚ) (⟨38619541,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_6_2v (by simp) n1056_6_2t7
private theorem n1056_6_2j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨4826647,11059200,by decide,by decide⟩ : ℚ) (⟨38619541,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_6_2v (by simp) n1056_6_2t8
private theorem n1056_6_2j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨4826647,11059200,by decide,by decide⟩ : ℚ) (⟨38619541,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_6_2v (by simp) n1056_6_2t10
private theorem n1056_6_3j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨38619541,88473600,by decide,by decide⟩ : ℚ) (⟨22353,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_6_3v (by simp) n1056_6_3t7
private theorem n1056_6_3j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨38619541,88473600,by decide,by decide⟩ : ℚ) (⟨22353,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_6_3v (by simp) n1056_6_3t8
private theorem n1056_6_3j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨38619541,88473600,by decide,by decide⟩ : ℚ) (⟨22353,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_6_3v (by simp) n1056_6_3t10
private theorem n1056_5_1j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨4826647,11059200,by decide,by decide⟩ : ℚ) (⟨22353,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_6_2j7 n1056_6_3j7
private theorem n1056_5_1j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨4826647,11059200,by decide,by decide⟩ : ℚ) (⟨22353,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_6_2j8 n1056_6_3j8
private theorem n1056_5_1j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨4826647,11059200,by decide,by decide⟩ : ℚ) (⟨22353,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_6_2j10 n1056_6_3j10
private theorem n1056_4_0j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨22353,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_5_0j7 n1056_5_1j7
private theorem n1056_4_0j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨22353,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_5_0j8 n1056_5_1j8
private theorem n1056_4_0j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨22353,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_5_0j10 n1056_5_1j10
private theorem n1056_5_2j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨22353,51200,by decide,by decide⟩ : ℚ) (⟨965977,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_5_2v (by simp) n1056_5_2t7
private theorem n1056_5_2j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨22353,51200,by decide,by decide⟩ : ℚ) (⟨965977,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_5_2v (by simp) n1056_5_2t8
private theorem n1056_5_2j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨22353,51200,by decide,by decide⟩ : ℚ) (⟨965977,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_5_2v (by simp) n1056_5_2t10
private theorem n1056_5_3j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨965977,2211840,by decide,by decide⟩ : ℚ) (⟨75493,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_5_3v (by simp) n1056_5_3t7
private theorem n1056_5_3j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨965977,2211840,by decide,by decide⟩ : ℚ) (⟨75493,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_5_3v (by simp) n1056_5_3t8
private theorem n1056_5_3j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨965977,2211840,by decide,by decide⟩ : ℚ) (⟨75493,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_5_3v (by simp) n1056_5_3t10
private theorem n1056_4_1j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨22353,51200,by decide,by decide⟩ : ℚ) (⟨75493,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_5_2j7 n1056_5_3j7
private theorem n1056_4_1j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨22353,51200,by decide,by decide⟩ : ℚ) (⟨75493,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_5_2j8 n1056_5_3j8
private theorem n1056_4_1j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨22353,51200,by decide,by decide⟩ : ℚ) (⟨75493,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_5_2j10 n1056_5_3j10
private theorem n1056_3_0j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨75493,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_4_0j7 n1056_4_1j7
private theorem n1056_3_0j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨75493,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_4_0j8 n1056_4_1j8
private theorem n1056_3_0j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨75493,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_4_0j10 n1056_4_1j10
private theorem n1056_4_2j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨75493,172800,by decide,by decide⟩ : ℚ) (⟨604369,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_4_2v (by simp) n1056_4_2t7
private theorem n1056_4_2j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨75493,172800,by decide,by decide⟩ : ℚ) (⟨604369,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_4_2v (by simp) n1056_4_2t8
private theorem n1056_4_2j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨75493,172800,by decide,by decide⟩ : ℚ) (⟨604369,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_4_2v (by simp) n1056_4_2t10
private theorem n1056_4_3j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨604369,1382400,by decide,by decide⟩ : ℚ) (⟨7,16,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_4_3v (by simp) n1056_4_3t7
private theorem n1056_4_3j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨604369,1382400,by decide,by decide⟩ : ℚ) (⟨7,16,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_4_3v (by simp) n1056_4_3t8
private theorem n1056_4_3j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨604369,1382400,by decide,by decide⟩ : ℚ) (⟨7,16,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_4_3v (by simp) n1056_4_3t10
private theorem n1056_3_1j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨75493,172800,by decide,by decide⟩ : ℚ) (⟨7,16,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_4_2j7 n1056_4_3j7
private theorem n1056_3_1j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨75493,172800,by decide,by decide⟩ : ℚ) (⟨7,16,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_4_2j8 n1056_4_3j8
private theorem n1056_3_1j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨75493,172800,by decide,by decide⟩ : ℚ) (⟨7,16,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_4_2j10 n1056_4_3j10
private theorem n1056_2_0j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨7,16,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_3_0j7 n1056_3_1j7
private theorem n1056_2_0j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨7,16,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_3_0j8 n1056_3_1j8
private theorem n1056_2_0j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨7,16,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_3_0j10 n1056_3_1j10
private theorem n1056_2_1j6 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨7,16,by decide,by decide⟩ : ℚ) (⟨2369,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes87) n1056_2_1v (fun _ => activeSpan87) n1056_2_1t6
private theorem n1056_3_2j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨7,16,by decide,by decide⟩ : ℚ) (⟨75707,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_3_2v (by simp) n1056_3_2t7
private theorem n1056_3_2j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨7,16,by decide,by decide⟩ : ℚ) (⟨75707,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_3_2v (by simp) n1056_3_2t8
private theorem n1056_3_2j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨7,16,by decide,by decide⟩ : ℚ) (⟨75707,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_3_2v (by simp) n1056_3_2t10
private theorem n1056_3_3j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨75707,172800,by decide,by decide⟩ : ℚ) (⟨2369,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_3_3v (by simp) n1056_3_3t7
private theorem n1056_3_3j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨75707,172800,by decide,by decide⟩ : ℚ) (⟨2369,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_3_3v (by simp) n1056_3_3t8
private theorem n1056_3_3j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨75707,172800,by decide,by decide⟩ : ℚ) (⟨2369,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_3_3v (by simp) n1056_3_3t10
private theorem n1056_2_1j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨7,16,by decide,by decide⟩ : ℚ) (⟨2369,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_3_2j7 n1056_3_3j7
private theorem n1056_2_1j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨7,16,by decide,by decide⟩ : ℚ) (⟨2369,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_3_2j8 n1056_3_3j8
private theorem n1056_2_1j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨7,16,by decide,by decide⟩ : ℚ) (⟨2369,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_3_2j10 n1056_3_3j10
private theorem n1056_1_0j6 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨2369,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1056_2_0j6 n1056_2_1j6
private theorem n1056_1_0j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨2369,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_2_0j7 n1056_2_1j7
private theorem n1056_1_0j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨2369,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_2_0j8 n1056_2_1j8
private theorem n1056_1_0j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨2369,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_2_0j10 n1056_2_1j10
private theorem n1056_2_2j5 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2369,5400,by decide,by decide⟩ : ℚ) (⟨1187,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_2_2v (by simp) n1056_2_2t5
private theorem n1056_2_2j6 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2369,5400,by decide,by decide⟩ : ℚ) (⟨1187,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes87) n1056_2_2v (fun _ => activeSpan87) n1056_2_2t6
private theorem n1056_3_4j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2369,5400,by decide,by decide⟩ : ℚ) (⟨2811,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_3_4v (by simp) n1056_3_4t10
private theorem n1056_4_8j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2369,5400,by decide,by decide⟩ : ℚ) (⟨121367,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_4_8v (by simp) n1056_4_8t7
private theorem n1056_4_8j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2369,5400,by decide,by decide⟩ : ℚ) (⟨121367,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_4_8v (by simp) n1056_4_8t8
private theorem n1056_4_9j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨121367,276480,by decide,by decide⟩ : ℚ) (⟨2811,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_4_9v (by simp) n1056_4_9t7
private theorem n1056_4_9j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨121367,276480,by decide,by decide⟩ : ℚ) (⟨2811,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_4_9v (by simp) n1056_4_9t8
private theorem n1056_3_4j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2369,5400,by decide,by decide⟩ : ℚ) (⟨2811,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_4_8j7 n1056_4_9j7
private theorem n1056_3_4j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2369,5400,by decide,by decide⟩ : ℚ) (⟨2811,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_4_8j8 n1056_4_9j8
private theorem n1056_4_10j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2811,6400,by decide,by decide⟩ : ℚ) (⟨607481,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_4_10v (by simp) n1056_4_10t7
private theorem n1056_4_10j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2811,6400,by decide,by decide⟩ : ℚ) (⟨607481,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_4_10v (by simp) n1056_4_10t8
private theorem n1056_4_10j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2811,6400,by decide,by decide⟩ : ℚ) (⟨607481,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_4_10v (by simp) n1056_4_10t10
private theorem n1056_4_11j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨607481,1382400,by decide,by decide⟩ : ℚ) (⟨1187,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_4_11v (by simp) n1056_4_11t7
private theorem n1056_4_11j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨607481,1382400,by decide,by decide⟩ : ℚ) (⟨1187,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_4_11v (by simp) n1056_4_11t8
private theorem n1056_4_11j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨607481,1382400,by decide,by decide⟩ : ℚ) (⟨1187,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_4_11v (by simp) n1056_4_11t10
private theorem n1056_3_5j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2811,6400,by decide,by decide⟩ : ℚ) (⟨1187,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_4_10j7 n1056_4_11j7
private theorem n1056_3_5j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2811,6400,by decide,by decide⟩ : ℚ) (⟨1187,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_4_10j8 n1056_4_11j8
private theorem n1056_3_5j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2811,6400,by decide,by decide⟩ : ℚ) (⟨1187,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_4_10j10 n1056_4_11j10
private theorem n1056_2_2j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2369,5400,by decide,by decide⟩ : ℚ) (⟨1187,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_3_4j7 n1056_3_5j7
private theorem n1056_2_2j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2369,5400,by decide,by decide⟩ : ℚ) (⟨1187,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_3_4j8 n1056_3_5j8
private theorem n1056_2_2j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2369,5400,by decide,by decide⟩ : ℚ) (⟨1187,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_3_4j10 n1056_3_5j10
private theorem n1056_2_3j5 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨1187,2700,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_2_3v (by simp) n1056_2_3t5
private theorem n1056_2_3j6 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨1187,2700,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes87) n1056_2_3v (fun _ => activeSpan87) n1056_2_3t6
private theorem n1056_4_12j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨1187,2700,by decide,by decide⟩ : ℚ) (⟨22517,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_4_12v (by simp) n1056_4_12t10
private theorem n1056_5_24j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨1187,2700,by decide,by decide⟩ : ℚ) (⟨4862863,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_5_24v (by simp) n1056_5_24t7
private theorem n1056_5_24j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨1187,2700,by decide,by decide⟩ : ℚ) (⟨4862863,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_5_24v (by simp) n1056_5_24t8
private theorem n1056_5_25j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨4862863,11059200,by decide,by decide⟩ : ℚ) (⟨22517,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_5_25v (by simp) n1056_5_25t7
private theorem n1056_5_25j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨4862863,11059200,by decide,by decide⟩ : ℚ) (⟨22517,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_5_25v (by simp) n1056_5_25t8
private theorem n1056_4_12j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨1187,2700,by decide,by decide⟩ : ℚ) (⟨22517,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_5_24j7 n1056_5_25j7
private theorem n1056_4_12j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨1187,2700,by decide,by decide⟩ : ℚ) (⟨22517,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_5_24j8 n1056_5_25j8
private theorem n1056_5_26j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨22517,51200,by decide,by decide⟩ : ℚ) (⟨4864373,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_5_26v (by simp) n1056_5_26t7
private theorem n1056_5_26j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨22517,51200,by decide,by decide⟩ : ℚ) (⟨4864373,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_5_26v (by simp) n1056_5_26t8
private theorem n1056_5_26j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨22517,51200,by decide,by decide⟩ : ℚ) (⟨4864373,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_5_26v (by simp) n1056_5_26t10
private theorem n1056_5_27j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨4864373,11059200,by decide,by decide⟩ : ℚ) (⟨15203,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_5_27v (by simp) n1056_5_27t7
private theorem n1056_5_27j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨4864373,11059200,by decide,by decide⟩ : ℚ) (⟨15203,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_5_27v (by simp) n1056_5_27t8
private theorem n1056_5_27j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨4864373,11059200,by decide,by decide⟩ : ℚ) (⟨15203,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_5_27v (by simp) n1056_5_27t10
private theorem n1056_4_13j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨22517,51200,by decide,by decide⟩ : ℚ) (⟨15203,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_5_26j7 n1056_5_27j7
private theorem n1056_4_13j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨22517,51200,by decide,by decide⟩ : ℚ) (⟨15203,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_5_26j8 n1056_5_27j8
private theorem n1056_4_13j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨22517,51200,by decide,by decide⟩ : ℚ) (⟨15203,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_5_26j10 n1056_5_27j10
private theorem n1056_3_6j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨1187,2700,by decide,by decide⟩ : ℚ) (⟨15203,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_4_12j7 n1056_4_13j7
private theorem n1056_3_6j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨1187,2700,by decide,by decide⟩ : ℚ) (⟨15203,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_4_12j8 n1056_4_13j8
private theorem n1056_3_6j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨1187,2700,by decide,by decide⟩ : ℚ) (⟨15203,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_4_12j10 n1056_4_13j10
private theorem n1056_5_28j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨15203,34560,by decide,by decide⟩ : ℚ) (⟨180201,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_5_28v (by simp) n1056_5_28t10
private theorem n1056_6_56j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨15203,34560,by decide,by decide⟩ : ℚ) (⟨38921671,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_6_56v (by simp) n1056_6_56t7
private theorem n1056_6_56j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨15203,34560,by decide,by decide⟩ : ℚ) (⟨38921671,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_6_56v (by simp) n1056_6_56t8
private theorem n1056_6_57j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨38921671,88473600,by decide,by decide⟩ : ℚ) (⟨180201,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_6_57v (by simp) n1056_6_57t7
private theorem n1056_6_57j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨38921671,88473600,by decide,by decide⟩ : ℚ) (⟨180201,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_6_57v (by simp) n1056_6_57t8
private theorem n1056_5_28j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨15203,34560,by decide,by decide⟩ : ℚ) (⟨180201,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_6_56j7 n1056_6_57j7
private theorem n1056_5_28j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨15203,34560,by decide,by decide⟩ : ℚ) (⟨180201,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_6_56j8 n1056_6_57j8
private theorem n1056_6_58j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨180201,409600,by decide,by decide⟩ : ℚ) (⟨38924909,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_6_58v (by simp) n1056_6_58t7
private theorem n1056_6_58j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨180201,409600,by decide,by decide⟩ : ℚ) (⟨38924909,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_6_58v (by simp) n1056_6_58t8
private theorem n1056_6_58j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨180201,409600,by decide,by decide⟩ : ℚ) (⟨38924909,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_6_58v (by simp) n1056_6_58t10
private theorem n1056_6_59j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨38924909,88473600,by decide,by decide⟩ : ℚ) (⟨608221,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_6_59v (by simp) n1056_6_59t7
private theorem n1056_6_59j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨38924909,88473600,by decide,by decide⟩ : ℚ) (⟨608221,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_6_59v (by simp) n1056_6_59t8
private theorem n1056_6_59j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨38924909,88473600,by decide,by decide⟩ : ℚ) (⟨608221,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_6_59v (by simp) n1056_6_59t10
private theorem n1056_5_29j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨180201,409600,by decide,by decide⟩ : ℚ) (⟨608221,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_6_58j7 n1056_6_59j7
private theorem n1056_5_29j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨180201,409600,by decide,by decide⟩ : ℚ) (⟨608221,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_6_58j8 n1056_6_59j8
private theorem n1056_5_29j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨180201,409600,by decide,by decide⟩ : ℚ) (⟨608221,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_6_58j10 n1056_6_59j10
private theorem n1056_4_14j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨15203,34560,by decide,by decide⟩ : ℚ) (⟨608221,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_5_28j7 n1056_5_29j7
private theorem n1056_4_14j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨15203,34560,by decide,by decide⟩ : ℚ) (⟨608221,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_5_28j8 n1056_5_29j8
private theorem n1056_4_14j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨15203,34560,by decide,by decide⟩ : ℚ) (⟨608221,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_5_28j10 n1056_5_29j10
private theorem n1056_6_60j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨608221,1382400,by decide,by decide⟩ : ℚ) (⟨288349,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_6_60v (by simp) n1056_6_60t10
private theorem n1056_7_120j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨608221,1382400,by decide,by decide⟩ : ℚ) (⟨311413303,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_7_120v (by simp) n1056_7_120t7
private theorem n1056_7_120j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨608221,1382400,by decide,by decide⟩ : ℚ) (⟨311413303,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_7_120v (by simp) n1056_7_120t8
private theorem n1056_7_121j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨311413303,707788800,by decide,by decide⟩ : ℚ) (⟨288349,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_7_121v (by simp) n1056_7_121t7
private theorem n1056_7_121j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨311413303,707788800,by decide,by decide⟩ : ℚ) (⟨288349,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_7_121v (by simp) n1056_7_121t8
private theorem n1056_6_60j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨608221,1382400,by decide,by decide⟩ : ℚ) (⟨288349,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_7_120j7 n1056_7_121j7
private theorem n1056_6_60j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨608221,1382400,by decide,by decide⟩ : ℚ) (⟨288349,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_7_120j8 n1056_7_121j8
private theorem n1056_7_122j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨288349,655360,by decide,by decide⟩ : ℚ) (⟨311419997,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_7_122v (by simp) n1056_7_122t7
private theorem n1056_7_122j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨288349,655360,by decide,by decide⟩ : ℚ) (⟨311419997,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_7_122v (by simp) n1056_7_122t8
private theorem n1056_7_122j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨288349,655360,by decide,by decide⟩ : ℚ) (⟨311419997,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_7_122v (by simp) n1056_7_122t10
private theorem n1056_7_123j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨311419997,707788800,by decide,by decide⟩ : ℚ) (⟨4865977,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_7_123v (by simp) n1056_7_123t7
private theorem n1056_7_123j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨311419997,707788800,by decide,by decide⟩ : ℚ) (⟨4865977,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_7_123v (by simp) n1056_7_123t8
private theorem n1056_7_123j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨311419997,707788800,by decide,by decide⟩ : ℚ) (⟨4865977,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_7_123v (by simp) n1056_7_123t10
private theorem n1056_6_61j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨288349,655360,by decide,by decide⟩ : ℚ) (⟨4865977,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_7_122j7 n1056_7_123j7
private theorem n1056_6_61j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨288349,655360,by decide,by decide⟩ : ℚ) (⟨4865977,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_7_122j8 n1056_7_123j8
private theorem n1056_6_61j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨288349,655360,by decide,by decide⟩ : ℚ) (⟨4865977,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_7_122j10 n1056_7_123j10
private theorem n1056_5_30j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨608221,1382400,by decide,by decide⟩ : ℚ) (⟨4865977,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_6_60j7 n1056_6_61j7
private theorem n1056_5_30j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨608221,1382400,by decide,by decide⟩ : ℚ) (⟨4865977,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_6_60j8 n1056_6_61j8
private theorem n1056_5_30j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨608221,1382400,by decide,by decide⟩ : ℚ) (⟨4865977,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_6_60j10 n1056_6_61j10
private theorem n1056_7_124j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨4865977,11059200,by decide,by decide⟩ : ℚ) (⟨11534241,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_7_124v (by simp) n1056_7_124t8
private theorem n1056_7_124j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨4865977,11059200,by decide,by decide⟩ : ℚ) (⟨11534241,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_7_124v (by simp) n1056_7_124t10
private theorem n1056_8_248j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨4865977,11059200,by decide,by decide⟩ : ℚ) (⟨498277739,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_248v (by simp) n1056_8_248t7
private theorem n1056_8_249j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨498277739,1132462080,by decide,by decide⟩ : ℚ) (⟨11534241,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_249v (by simp) n1056_8_249t7
private theorem n1056_7_124j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨4865977,11059200,by decide,by decide⟩ : ℚ) (⟨11534241,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_8_248j7 n1056_8_249j7
private theorem n1056_8_250j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨11534241,26214400,by decide,by decide⟩ : ℚ) (⟨2491402301,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_250v (by simp) n1056_8_250t7
private theorem n1056_8_250j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨11534241,26214400,by decide,by decide⟩ : ℚ) (⟨2491402301,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_250v (by simp) n1056_8_250t8
private theorem n1056_8_250j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨11534241,26214400,by decide,by decide⟩ : ℚ) (⟨2491402301,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_250v (by simp) n1056_8_250t10
private theorem n1056_8_251j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2491402301,5662310400,by decide,by decide⟩ : ℚ) (⟨38928241,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_251v (by simp) n1056_8_251t7
private theorem n1056_8_251j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2491402301,5662310400,by decide,by decide⟩ : ℚ) (⟨38928241,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_251v (by simp) n1056_8_251t8
private theorem n1056_8_251j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2491402301,5662310400,by decide,by decide⟩ : ℚ) (⟨38928241,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_251v (by simp) n1056_8_251t10
private theorem n1056_7_125j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨11534241,26214400,by decide,by decide⟩ : ℚ) (⟨38928241,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_8_250j7 n1056_8_251j7
private theorem n1056_7_125j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨11534241,26214400,by decide,by decide⟩ : ℚ) (⟨38928241,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_8_250j8 n1056_8_251j8
private theorem n1056_7_125j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨11534241,26214400,by decide,by decide⟩ : ℚ) (⟨38928241,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_8_250j10 n1056_8_251j10
private theorem n1056_6_62j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨4865977,11059200,by decide,by decide⟩ : ℚ) (⟨38928241,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_7_124j7 n1056_7_125j7
private theorem n1056_6_62j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨4865977,11059200,by decide,by decide⟩ : ℚ) (⟨38928241,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_7_124j8 n1056_7_125j8
private theorem n1056_6_62j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨4865977,11059200,by decide,by decide⟩ : ℚ) (⟨38928241,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_7_124j10 n1056_7_125j10
private theorem n1056_8_252j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨38928241,88473600,by decide,by decide⟩ : ℚ) (⟨92274497,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_252v (by simp) n1056_8_252t7
private theorem n1056_8_252j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨38928241,88473600,by decide,by decide⟩ : ℚ) (⟨92274497,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_252v (by simp) n1056_8_252t8
private theorem n1056_8_252j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨38928241,88473600,by decide,by decide⟩ : ℚ) (⟨92274497,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_252v (by simp) n1056_8_252t10
private theorem n1056_8_253j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨92274497,209715200,by decide,by decide⟩ : ℚ) (⟨62285357,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_253v (by simp) n1056_8_253t8
private theorem n1056_8_253j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨92274497,209715200,by decide,by decide⟩ : ℚ) (⟨62285357,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_253v (by simp) n1056_8_253t10
private theorem n1056_9_506j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨92274497,209715200,by decide,by decide⟩ : ℚ) (⟨19931303933,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_9_506v (by simp) n1056_9_506t7
private theorem n1056_9_507j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨19931303933,45298483200,by decide,by decide⟩ : ℚ) (⟨62285357,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_9_507v (by simp) n1056_9_507t7
private theorem n1056_8_253j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨92274497,209715200,by decide,by decide⟩ : ℚ) (⟨62285357,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_9_506j7 n1056_9_507j7
private theorem n1056_7_126j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨38928241,88473600,by decide,by decide⟩ : ℚ) (⟨62285357,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_8_252j7 n1056_8_253j7
private theorem n1056_7_126j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨38928241,88473600,by decide,by decide⟩ : ℚ) (⟨62285357,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_8_252j8 n1056_8_253j8
private theorem n1056_7_126j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨38928241,88473600,by decide,by decide⟩ : ℚ) (⟨62285357,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_8_252j10 n1056_8_253j10
private theorem n1056_7_127j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨62285357,141557760,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_7_127v (by simp) n1056_7_127t8
private theorem n1056_8_254j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨62285357,141557760,by decide,by decide⟩ : ℚ) (⟨2491416001,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_254v (by simp) n1056_8_254t10
private theorem n1056_9_508j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨62285357,141557760,by decide,by decide⟩ : ℚ) (⟨738197121,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_9_508v (by simp) n1056_9_508t7
private theorem n1056_9_509j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨738197121,1677721600,by decide,by decide⟩ : ℚ) (⟨2491416001,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_9_509v (by simp) n1056_9_509t7
private theorem n1056_8_254j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨62285357,141557760,by decide,by decide⟩ : ℚ) (⟨2491416001,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_9_508j7 n1056_9_509j7
private theorem n1056_8_255j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2491416001,5662310400,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_255v (by simp) n1056_8_255t7
private theorem n1056_8_255j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2491416001,5662310400,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1056_8_255v (by simp) n1056_8_255t10
private theorem n1056_7_127j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨62285357,141557760,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_8_254j7 n1056_8_255j7
private theorem n1056_7_127j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨62285357,141557760,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_8_254j10 n1056_8_255j10
private theorem n1056_6_63j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨38928241,88473600,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_7_126j7 n1056_7_127j7
private theorem n1056_6_63j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨38928241,88473600,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_7_126j8 n1056_7_127j8
private theorem n1056_6_63j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨38928241,88473600,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_7_126j10 n1056_7_127j10
private theorem n1056_5_31j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨4865977,11059200,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_6_62j7 n1056_6_63j7
private theorem n1056_5_31j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨4865977,11059200,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_6_62j8 n1056_6_63j8
private theorem n1056_5_31j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨4865977,11059200,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_6_62j10 n1056_6_63j10
private theorem n1056_4_15j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨608221,1382400,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_5_30j7 n1056_5_31j7
private theorem n1056_4_15j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨608221,1382400,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_5_30j8 n1056_5_31j8
private theorem n1056_4_15j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨608221,1382400,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_5_30j10 n1056_5_31j10
private theorem n1056_3_7j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨15203,34560,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_4_14j7 n1056_4_15j7
private theorem n1056_3_7j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨15203,34560,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_4_14j8 n1056_4_15j8
private theorem n1056_3_7j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨15203,34560,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_4_14j10 n1056_4_15j10
private theorem n1056_2_3j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨1187,2700,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_3_6j7 n1056_3_7j7
private theorem n1056_2_3j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨1187,2700,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_3_6j8 n1056_3_7j8
private theorem n1056_2_3j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨1187,2700,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_3_6j10 n1056_3_7j10
private theorem n1056_1_1j5 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2369,5400,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1056_2_2j5 n1056_2_3j5
private theorem n1056_1_1j6 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2369,5400,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1056_2_2j6 n1056_2_3j6
private theorem n1056_1_1j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2369,5400,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_2_2j7 n1056_2_3j7
private theorem n1056_1_1j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2369,5400,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_2_2j8 n1056_2_3j8
private theorem n1056_1_1j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨2369,5400,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_2_2j10 n1056_2_3j10
private theorem n1056_0_0j5 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1056_1_0j5 n1056_1_1j5
private theorem n1056_0_0j6 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1056_1_0j6 n1056_1_1j6
private theorem n1056_0_0j7 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1056_1_0j7 n1056_1_1j7
private theorem n1056_0_0j8 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1056_1_0j8 n1056_1_1j8
private theorem n1056_0_0j10 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1056_1_0j10 n1056_1_1j10
private theorem n1056_0_0j4 : SpanFeatureComponent (atomOwner ⟨1056,by decide⟩) 87 (⟨589,1350,by decide,by decide⟩ : ℚ) (⟨11,25,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion94.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1056_valid endpointValue1057_valid endpointPass1056_4
theorem atomReplay1056 : Numerics.SpanFeatureBounds (atomOwner ⟨1056,by decide⟩) (atomSpan ⟨1056,by decide⟩) (atomLeft ⟨1056,by decide⟩) (atomRight ⟨1056,by decide⟩) := by
  have hs : atomSpan ⟨1056,by decide⟩ = 87 := by decide +kernel
  have hl : atomLeft ⟨1056,by decide⟩ = (⟨589,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1056,by decide⟩ = (⟨11,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1056_0_0j0
  · exact n1056_0_0j1
  · exact n1056_0_0j2
  · exact n1056_0_0j3
  · exact n1056_0_0j4
  · exact n1056_0_0j5
  · exact n1056_0_0j6
  · exact n1056_0_0j7
  · exact n1056_0_0j8
  · exact n1056_0_0j9
  · exact n1056_0_0j10
private theorem n1057_0_0j0 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_0_0v (by simp) n1057_0_0t0
private theorem n1057_0_0j1 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_0_0v (by simp) n1057_0_0t1
private theorem n1057_0_0j2 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_0_0v (by simp) n1057_0_0t2
private theorem n1057_0_0j3 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_0_0v (by simp) n1057_0_0t3
private theorem n1057_0_0j9 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_0_0v (by simp) n1057_0_0t9
private theorem n1057_1_0j5 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨2383,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_1_0v (by simp) n1057_1_0t5
private theorem n1057_3_0j6 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨76049,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes88) n1057_3_0v (fun _ => activeSpan88) n1057_3_0t6
private theorem n1057_7_0j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨311427359,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_0v (by simp) n1057_7_0t8
private theorem n1057_8_0j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨2491417151,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_8_0v (by simp) n1057_8_0t7
private theorem n1057_8_0j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨2491417151,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_8_0v (by simp) n1057_8_0t10
private theorem n1057_8_1j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2491417151,5662310400,by decide,by decide⟩ : ℚ) (⟨311427359,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_8_1v (by simp) n1057_8_1t7
private theorem n1057_8_1j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2491417151,5662310400,by decide,by decide⟩ : ℚ) (⟨311427359,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_8_1v (by simp) n1057_8_1t10
private theorem n1057_7_0j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨311427359,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_8_0j7 n1057_8_1j7
private theorem n1057_7_0j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨311427359,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_8_0j10 n1057_8_1j10
private theorem n1057_7_1j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨311427359,707788800,by decide,by decide⟩ : ℚ) (⟨38928527,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_1v (by simp) n1057_7_1t8
private theorem n1057_8_2j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨311427359,707788800,by decide,by decide⟩ : ℚ) (⟨92274879,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_8_2v (by simp) n1057_8_2t7
private theorem n1057_8_2j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨311427359,707788800,by decide,by decide⟩ : ℚ) (⟨92274879,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_8_2v (by simp) n1057_8_2t10
private theorem n1057_8_3j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨92274879,209715200,by decide,by decide⟩ : ℚ) (⟨38928527,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_8_3v (by simp) n1057_8_3t7
private theorem n1057_8_3j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨92274879,209715200,by decide,by decide⟩ : ℚ) (⟨38928527,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_8_3v (by simp) n1057_8_3t10
private theorem n1057_7_1j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨311427359,707788800,by decide,by decide⟩ : ℚ) (⟨38928527,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_8_2j7 n1057_8_3j7
private theorem n1057_7_1j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨311427359,707788800,by decide,by decide⟩ : ℚ) (⟨38928527,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_8_2j10 n1057_8_3j10
private theorem n1057_6_0j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨38928527,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_7_0j7 n1057_7_1j7
private theorem n1057_6_0j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨38928527,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_7_0j8 n1057_7_1j8
private theorem n1057_6_0j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨38928527,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_7_0j10 n1057_7_1j10
private theorem n1057_7_2j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨38928527,88473600,by decide,by decide⟩ : ℚ) (⟨11534431,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_2v (by simp) n1057_7_2t8
private theorem n1057_8_4j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨38928527,88473600,by decide,by decide⟩ : ℚ) (⟨2491430851,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_8_4v (by simp) n1057_8_4t7
private theorem n1057_8_4j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨38928527,88473600,by decide,by decide⟩ : ℚ) (⟨2491430851,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_8_4v (by simp) n1057_8_4t10
private theorem n1057_8_5j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2491430851,5662310400,by decide,by decide⟩ : ℚ) (⟨11534431,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_8_5v (by simp) n1057_8_5t7
private theorem n1057_8_5j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2491430851,5662310400,by decide,by decide⟩ : ℚ) (⟨11534431,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_8_5v (by simp) n1057_8_5t10
private theorem n1057_7_2j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨38928527,88473600,by decide,by decide⟩ : ℚ) (⟨11534431,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_8_4j7 n1057_8_5j7
private theorem n1057_7_2j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨38928527,88473600,by decide,by decide⟩ : ℚ) (⟨11534431,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_8_4j10 n1057_8_5j10
private theorem n1057_7_3j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11534431,26214400,by decide,by decide⟩ : ℚ) (⟨4866119,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_3v (by simp) n1057_7_3t8
private theorem n1057_7_3j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11534431,26214400,by decide,by decide⟩ : ℚ) (⟨4866119,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_3v (by simp) n1057_7_3t10
private theorem n1057_8_6j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11534431,26214400,by decide,by decide⟩ : ℚ) (⟨2491444457,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_8_6v (by simp) n1057_8_6t7
private theorem n1057_8_7j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2491444457,5662310400,by decide,by decide⟩ : ℚ) (⟨4866119,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_8_7v (by simp) n1057_8_7t7
private theorem n1057_7_3j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11534431,26214400,by decide,by decide⟩ : ℚ) (⟨4866119,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_8_6j7 n1057_8_7j7
private theorem n1057_6_1j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨38928527,88473600,by decide,by decide⟩ : ℚ) (⟨4866119,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_7_2j7 n1057_7_3j7
private theorem n1057_6_1j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨38928527,88473600,by decide,by decide⟩ : ℚ) (⟨4866119,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_7_2j8 n1057_7_3j8
private theorem n1057_6_1j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨38928527,88473600,by decide,by decide⟩ : ℚ) (⟨4866119,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_7_2j10 n1057_7_3j10
private theorem n1057_5_0j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨4866119,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_6_0j7 n1057_6_1j7
private theorem n1057_5_0j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨4866119,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_6_0j8 n1057_6_1j8
private theorem n1057_5_0j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨4866119,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_6_0j10 n1057_6_1j10
private theorem n1057_7_4j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4866119,11059200,by decide,by decide⟩ : ℚ) (⟨311434147,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_4v (by simp) n1057_7_4t7
private theorem n1057_7_4j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4866119,11059200,by decide,by decide⟩ : ℚ) (⟨311434147,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_4v (by simp) n1057_7_4t8
private theorem n1057_7_4j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4866119,11059200,by decide,by decide⟩ : ℚ) (⟨311434147,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_4v (by simp) n1057_7_4t10
private theorem n1057_7_5j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨311434147,707788800,by decide,by decide⟩ : ℚ) (⟨1441839,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_5v (by simp) n1057_7_5t7
private theorem n1057_7_5j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨311434147,707788800,by decide,by decide⟩ : ℚ) (⟨1441839,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_5v (by simp) n1057_7_5t8
private theorem n1057_7_5j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨311434147,707788800,by decide,by decide⟩ : ℚ) (⟨1441839,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_5v (by simp) n1057_7_5t10
private theorem n1057_6_2j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4866119,11059200,by decide,by decide⟩ : ℚ) (⟨1441839,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_7_4j7 n1057_7_5j7
private theorem n1057_6_2j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4866119,11059200,by decide,by decide⟩ : ℚ) (⟨1441839,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_7_4j8 n1057_7_5j8
private theorem n1057_6_2j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4866119,11059200,by decide,by decide⟩ : ℚ) (⟨1441839,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_7_4j10 n1057_7_5j10
private theorem n1057_6_3j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1441839,3276800,by decide,by decide⟩ : ℚ) (⟨608291,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_6_3v (by simp) n1057_6_3t10
private theorem n1057_7_6j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1441839,3276800,by decide,by decide⟩ : ℚ) (⟨311440841,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_6v (by simp) n1057_7_6t7
private theorem n1057_7_6j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1441839,3276800,by decide,by decide⟩ : ℚ) (⟨311440841,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_6v (by simp) n1057_7_6t8
private theorem n1057_7_7j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨311440841,707788800,by decide,by decide⟩ : ℚ) (⟨608291,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_7v (by simp) n1057_7_7t7
private theorem n1057_7_7j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨311440841,707788800,by decide,by decide⟩ : ℚ) (⟨608291,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_7v (by simp) n1057_7_7t8
private theorem n1057_6_3j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1441839,3276800,by decide,by decide⟩ : ℚ) (⟨608291,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_7_6j7 n1057_7_7j7
private theorem n1057_6_3j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1441839,3276800,by decide,by decide⟩ : ℚ) (⟨608291,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_7_6j8 n1057_7_7j8
private theorem n1057_5_1j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4866119,11059200,by decide,by decide⟩ : ℚ) (⟨608291,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_6_2j7 n1057_6_3j7
private theorem n1057_5_1j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4866119,11059200,by decide,by decide⟩ : ℚ) (⟨608291,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_6_2j8 n1057_6_3j8
private theorem n1057_5_1j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4866119,11059200,by decide,by decide⟩ : ℚ) (⟨608291,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_6_2j10 n1057_6_3j10
private theorem n1057_4_0j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨608291,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_5_0j7 n1057_5_1j7
private theorem n1057_4_0j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨608291,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_5_0j8 n1057_5_1j8
private theorem n1057_4_0j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨608291,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_5_0j10 n1057_5_1j10
private theorem n1057_6_4j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨608291,1382400,by decide,by decide⟩ : ℚ) (⟨38931859,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_6_4v (by simp) n1057_6_4t7
private theorem n1057_6_4j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨608291,1382400,by decide,by decide⟩ : ℚ) (⟨38931859,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_6_4v (by simp) n1057_6_4t8
private theorem n1057_6_4j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨608291,1382400,by decide,by decide⟩ : ℚ) (⟨38931859,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_6_4v (by simp) n1057_6_4t10
private theorem n1057_6_5j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨38931859,88473600,by decide,by decide⟩ : ℚ) (⟨180247,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_6_5v (by simp) n1057_6_5t7
private theorem n1057_6_5j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨38931859,88473600,by decide,by decide⟩ : ℚ) (⟨180247,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_6_5v (by simp) n1057_6_5t8
private theorem n1057_6_5j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨38931859,88473600,by decide,by decide⟩ : ℚ) (⟨180247,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_6_5v (by simp) n1057_6_5t10
private theorem n1057_5_2j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨608291,1382400,by decide,by decide⟩ : ℚ) (⟨180247,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_6_4j7 n1057_6_5j7
private theorem n1057_5_2j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨608291,1382400,by decide,by decide⟩ : ℚ) (⟨180247,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_6_4j8 n1057_6_5j8
private theorem n1057_5_2j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨608291,1382400,by decide,by decide⟩ : ℚ) (⟨180247,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_6_4j10 n1057_6_5j10
private theorem n1057_5_3j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨180247,409600,by decide,by decide⟩ : ℚ) (⟨76049,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_5_3v (by simp) n1057_5_3t10
private theorem n1057_6_6j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨180247,409600,by decide,by decide⟩ : ℚ) (⟨38935097,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_6_6v (by simp) n1057_6_6t7
private theorem n1057_6_6j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨180247,409600,by decide,by decide⟩ : ℚ) (⟨38935097,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_6_6v (by simp) n1057_6_6t8
private theorem n1057_6_7j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨38935097,88473600,by decide,by decide⟩ : ℚ) (⟨76049,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_6_7v (by simp) n1057_6_7t7
private theorem n1057_6_7j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨38935097,88473600,by decide,by decide⟩ : ℚ) (⟨76049,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_6_7v (by simp) n1057_6_7t8
private theorem n1057_5_3j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨180247,409600,by decide,by decide⟩ : ℚ) (⟨76049,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_6_6j7 n1057_6_7j7
private theorem n1057_5_3j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨180247,409600,by decide,by decide⟩ : ℚ) (⟨76049,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_6_6j8 n1057_6_7j8
private theorem n1057_4_1j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨608291,1382400,by decide,by decide⟩ : ℚ) (⟨76049,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_5_2j7 n1057_5_3j7
private theorem n1057_4_1j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨608291,1382400,by decide,by decide⟩ : ℚ) (⟨76049,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_5_2j8 n1057_5_3j8
private theorem n1057_4_1j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨608291,1382400,by decide,by decide⟩ : ℚ) (⟨76049,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_5_2j10 n1057_5_3j10
private theorem n1057_3_0j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨76049,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_4_0j7 n1057_4_1j7
private theorem n1057_3_0j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨76049,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_4_0j8 n1057_4_1j8
private theorem n1057_3_0j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨76049,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_4_0j10 n1057_4_1j10
private theorem n1057_3_1j6 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76049,172800,by decide,by decide⟩ : ℚ) (⟨1189,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes88) n1057_3_1v (fun _ => activeSpan88) n1057_3_1t6
private theorem n1057_5_4j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76049,172800,by decide,by decide⟩ : ℚ) (⟨4867723,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_5_4v (by simp) n1057_5_4t7
private theorem n1057_5_4j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76049,172800,by decide,by decide⟩ : ℚ) (⟨4867723,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_5_4v (by simp) n1057_5_4t8
private theorem n1057_5_4j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76049,172800,by decide,by decide⟩ : ℚ) (⟨4867723,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_5_4v (by simp) n1057_5_4t10
private theorem n1057_5_5j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4867723,11059200,by decide,by decide⟩ : ℚ) (⟨22539,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_5_5v (by simp) n1057_5_5t7
private theorem n1057_5_5j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4867723,11059200,by decide,by decide⟩ : ℚ) (⟨22539,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_5_5v (by simp) n1057_5_5t8
private theorem n1057_5_5j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4867723,11059200,by decide,by decide⟩ : ℚ) (⟨22539,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_5_5v (by simp) n1057_5_5t10
private theorem n1057_4_2j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76049,172800,by decide,by decide⟩ : ℚ) (⟨22539,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_5_4j7 n1057_5_5j7
private theorem n1057_4_2j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76049,172800,by decide,by decide⟩ : ℚ) (⟨22539,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_5_4j8 n1057_5_5j8
private theorem n1057_4_2j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76049,172800,by decide,by decide⟩ : ℚ) (⟨22539,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_5_4j10 n1057_5_5j10
private theorem n1057_4_3j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨22539,51200,by decide,by decide⟩ : ℚ) (⟨1189,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_4_3v (by simp) n1057_4_3t10
private theorem n1057_5_6j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨22539,51200,by decide,by decide⟩ : ℚ) (⟨4869233,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_5_6v (by simp) n1057_5_6t7
private theorem n1057_5_6j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨22539,51200,by decide,by decide⟩ : ℚ) (⟨4869233,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_5_6v (by simp) n1057_5_6t8
private theorem n1057_5_7j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4869233,11059200,by decide,by decide⟩ : ℚ) (⟨1189,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_5_7v (by simp) n1057_5_7t7
private theorem n1057_5_7j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4869233,11059200,by decide,by decide⟩ : ℚ) (⟨1189,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_5_7v (by simp) n1057_5_7t8
private theorem n1057_4_3j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨22539,51200,by decide,by decide⟩ : ℚ) (⟨1189,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_5_6j7 n1057_5_7j7
private theorem n1057_4_3j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨22539,51200,by decide,by decide⟩ : ℚ) (⟨1189,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_5_6j8 n1057_5_7j8
private theorem n1057_3_1j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76049,172800,by decide,by decide⟩ : ℚ) (⟨1189,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_4_2j7 n1057_4_3j7
private theorem n1057_3_1j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76049,172800,by decide,by decide⟩ : ℚ) (⟨1189,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_4_2j8 n1057_4_3j8
private theorem n1057_3_1j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76049,172800,by decide,by decide⟩ : ℚ) (⟨1189,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_4_2j10 n1057_4_3j10
private theorem n1057_2_0j6 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨1189,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1057_3_0j6 n1057_3_1j6
private theorem n1057_2_0j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨1189,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_3_0j7 n1057_3_1j7
private theorem n1057_2_0j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨1189,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_3_0j8 n1057_3_1j8
private theorem n1057_2_0j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨1189,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_3_0j10 n1057_3_1j10
private theorem n1057_2_1j6 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1189,2700,by decide,by decide⟩ : ℚ) (⟨2383,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes88) n1057_2_1v (fun _ => activeSpan88) n1057_2_1t6
private theorem n1057_4_4j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1189,2700,by decide,by decide⟩ : ℚ) (⟨609031,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_4_4v (by simp) n1057_4_4t7
private theorem n1057_4_4j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1189,2700,by decide,by decide⟩ : ℚ) (⟨609031,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_4_4v (by simp) n1057_4_4t8
private theorem n1057_4_4j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1189,2700,by decide,by decide⟩ : ℚ) (⟨609031,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_4_4v (by simp) n1057_4_4t10
private theorem n1057_4_5j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨609031,1382400,by decide,by decide⟩ : ℚ) (⟨2821,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_4_5v (by simp) n1057_4_5t7
private theorem n1057_4_5j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨609031,1382400,by decide,by decide⟩ : ℚ) (⟨2821,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_4_5v (by simp) n1057_4_5t8
private theorem n1057_4_5j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨609031,1382400,by decide,by decide⟩ : ℚ) (⟨2821,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_4_5v (by simp) n1057_4_5t10
private theorem n1057_3_2j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1189,2700,by decide,by decide⟩ : ℚ) (⟨2821,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_4_4j7 n1057_4_5j7
private theorem n1057_3_2j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1189,2700,by decide,by decide⟩ : ℚ) (⟨2821,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_4_4j8 n1057_4_5j8
private theorem n1057_3_2j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1189,2700,by decide,by decide⟩ : ℚ) (⟨2821,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_4_4j10 n1057_4_5j10
private theorem n1057_3_3j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2821,6400,by decide,by decide⟩ : ℚ) (⟨2383,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_3_3v (by simp) n1057_3_3t10
private theorem n1057_4_6j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2821,6400,by decide,by decide⟩ : ℚ) (⟨609677,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_4_6v (by simp) n1057_4_6t7
private theorem n1057_4_6j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2821,6400,by decide,by decide⟩ : ℚ) (⟨609677,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_4_6v (by simp) n1057_4_6t8
private theorem n1057_4_7j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨609677,1382400,by decide,by decide⟩ : ℚ) (⟨2383,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_4_7v (by simp) n1057_4_7t7
private theorem n1057_4_7j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨609677,1382400,by decide,by decide⟩ : ℚ) (⟨2383,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_4_7v (by simp) n1057_4_7t8
private theorem n1057_3_3j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2821,6400,by decide,by decide⟩ : ℚ) (⟨2383,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_4_6j7 n1057_4_7j7
private theorem n1057_3_3j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2821,6400,by decide,by decide⟩ : ℚ) (⟨2383,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_4_6j8 n1057_4_7j8
private theorem n1057_2_1j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1189,2700,by decide,by decide⟩ : ℚ) (⟨2383,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_3_2j7 n1057_3_3j7
private theorem n1057_2_1j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1189,2700,by decide,by decide⟩ : ℚ) (⟨2383,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_3_2j8 n1057_3_3j8
private theorem n1057_2_1j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1189,2700,by decide,by decide⟩ : ℚ) (⟨2383,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_3_2j10 n1057_3_3j10
private theorem n1057_1_0j6 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨2383,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1057_2_0j6 n1057_2_1j6
private theorem n1057_1_0j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨2383,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_2_0j7 n1057_2_1j7
private theorem n1057_1_0j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨2383,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_2_0j8 n1057_2_1j8
private theorem n1057_1_0j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨2383,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_2_0j10 n1057_2_1j10
private theorem n1057_2_2j5 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2383,5400,by decide,by decide⟩ : ℚ) (⟨177,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_2_2v (by simp) n1057_2_2t5
private theorem n1057_2_2j6 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2383,5400,by decide,by decide⟩ : ℚ) (⟨177,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes88) n1057_2_2v (fun _ => activeSpan88) n1057_2_2t6
private theorem n1057_3_4j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2383,5400,by decide,by decide⟩ : ℚ) (⟨76357,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_3_4v (by simp) n1057_3_4t7
private theorem n1057_3_4j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2383,5400,by decide,by decide⟩ : ℚ) (⟨76357,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_3_4v (by simp) n1057_3_4t8
private theorem n1057_3_4j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2383,5400,by decide,by decide⟩ : ℚ) (⟨76357,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_3_4v (by simp) n1057_3_4t10
private theorem n1057_3_5j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76357,172800,by decide,by decide⟩ : ℚ) (⟨177,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_3_5v (by simp) n1057_3_5t7
private theorem n1057_3_5j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76357,172800,by decide,by decide⟩ : ℚ) (⟨177,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_3_5v (by simp) n1057_3_5t8
private theorem n1057_3_5j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76357,172800,by decide,by decide⟩ : ℚ) (⟨177,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_3_5v (by simp) n1057_3_5t10
private theorem n1057_2_2j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2383,5400,by decide,by decide⟩ : ℚ) (⟨177,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_3_4j7 n1057_3_5j7
private theorem n1057_2_2j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2383,5400,by decide,by decide⟩ : ℚ) (⟨177,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_3_4j8 n1057_3_5j8
private theorem n1057_2_2j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2383,5400,by decide,by decide⟩ : ℚ) (⟨177,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_3_4j10 n1057_3_5j10
private theorem n1057_2_3j6 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨177,400,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes88) n1057_2_3v (fun _ => activeSpan88) n1057_2_3t6
private theorem n1057_3_6j5 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨177,400,by decide,by decide⟩ : ℚ) (⟨76571,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_3_6v (by simp) n1057_3_6t5
private theorem n1057_4_12j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨177,400,by decide,by decide⟩ : ℚ) (⟨612143,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_4_12v (by simp) n1057_4_12t7
private theorem n1057_4_12j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨177,400,by decide,by decide⟩ : ℚ) (⟨612143,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_4_12v (by simp) n1057_4_12t8
private theorem n1057_4_12j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨177,400,by decide,by decide⟩ : ℚ) (⟨612143,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_4_12v (by simp) n1057_4_12t10
private theorem n1057_4_13j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨612143,1382400,by decide,by decide⟩ : ℚ) (⟨76571,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_4_13v (by simp) n1057_4_13t7
private theorem n1057_4_13j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨612143,1382400,by decide,by decide⟩ : ℚ) (⟨76571,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_4_13v (by simp) n1057_4_13t8
private theorem n1057_4_13j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨612143,1382400,by decide,by decide⟩ : ℚ) (⟨76571,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_4_13v (by simp) n1057_4_13t10
private theorem n1057_3_6j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨177,400,by decide,by decide⟩ : ℚ) (⟨76571,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_4_12j7 n1057_4_13j7
private theorem n1057_3_6j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨177,400,by decide,by decide⟩ : ℚ) (⟨76571,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_4_12j8 n1057_4_13j8
private theorem n1057_3_6j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨177,400,by decide,by decide⟩ : ℚ) (⟨76571,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_4_12j10 n1057_4_13j10
private theorem n1057_3_7j5 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76571,172800,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_3_7v (by simp) n1057_3_7t5
private theorem n1057_5_28j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76571,172800,by decide,by decide⟩ : ℚ) (⟨4902211,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_5_28v (by simp) n1057_5_28t7
private theorem n1057_5_28j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76571,172800,by decide,by decide⟩ : ℚ) (⟨4902211,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_5_28v (by simp) n1057_5_28t8
private theorem n1057_5_28j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76571,172800,by decide,by decide⟩ : ℚ) (⟨4902211,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_5_28v (by simp) n1057_5_28t10
private theorem n1057_5_29j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4902211,11059200,by decide,by decide⟩ : ℚ) (⟨22703,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_5_29v (by simp) n1057_5_29t7
private theorem n1057_5_29j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4902211,11059200,by decide,by decide⟩ : ℚ) (⟨22703,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_5_29v (by simp) n1057_5_29t8
private theorem n1057_5_29j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4902211,11059200,by decide,by decide⟩ : ℚ) (⟨22703,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_5_29v (by simp) n1057_5_29t10
private theorem n1057_4_14j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76571,172800,by decide,by decide⟩ : ℚ) (⟨22703,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_5_28j7 n1057_5_29j7
private theorem n1057_4_14j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76571,172800,by decide,by decide⟩ : ℚ) (⟨22703,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_5_28j8 n1057_5_29j8
private theorem n1057_4_14j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76571,172800,by decide,by decide⟩ : ℚ) (⟨22703,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_5_28j10 n1057_5_29j10
private theorem n1057_6_60j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨22703,51200,by decide,by decide⟩ : ℚ) (⟨39237227,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_6_60v (by simp) n1057_6_60t7
private theorem n1057_6_60j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨22703,51200,by decide,by decide⟩ : ℚ) (⟨39237227,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_6_60v (by simp) n1057_6_60t8
private theorem n1057_6_60j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨22703,51200,by decide,by decide⟩ : ℚ) (⟨39237227,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_6_60v (by simp) n1057_6_60t10
private theorem n1057_6_61j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨39237227,88473600,by decide,by decide⟩ : ℚ) (⟨4905449,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_6_61v (by simp) n1057_6_61t7
private theorem n1057_6_61j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨39237227,88473600,by decide,by decide⟩ : ℚ) (⟨4905449,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_6_61v (by simp) n1057_6_61t8
private theorem n1057_6_61j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨39237227,88473600,by decide,by decide⟩ : ℚ) (⟨4905449,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_6_61v (by simp) n1057_6_61t10
private theorem n1057_5_30j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨22703,51200,by decide,by decide⟩ : ℚ) (⟨4905449,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_6_60j7 n1057_6_61j7
private theorem n1057_5_30j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨22703,51200,by decide,by decide⟩ : ℚ) (⟨4905449,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_6_60j8 n1057_6_61j8
private theorem n1057_5_30j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨22703,51200,by decide,by decide⟩ : ℚ) (⟨4905449,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_6_60j10 n1057_6_61j10
private theorem n1057_7_124j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4905449,11059200,by decide,by decide⟩ : ℚ) (⟨313973947,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_124v (by simp) n1057_7_124t7
private theorem n1057_7_124j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4905449,11059200,by decide,by decide⟩ : ℚ) (⟨313973947,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_124v (by simp) n1057_7_124t8
private theorem n1057_7_124j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4905449,11059200,by decide,by decide⟩ : ℚ) (⟨313973947,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_124v (by simp) n1057_7_124t10
private theorem n1057_7_125j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨313973947,707788800,by decide,by decide⟩ : ℚ) (⟨1453699,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_125v (by simp) n1057_7_125t7
private theorem n1057_7_125j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨313973947,707788800,by decide,by decide⟩ : ℚ) (⟨1453699,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_125v (by simp) n1057_7_125t8
private theorem n1057_7_125j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨313973947,707788800,by decide,by decide⟩ : ℚ) (⟨1453699,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_125v (by simp) n1057_7_125t10
private theorem n1057_6_62j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4905449,11059200,by decide,by decide⟩ : ℚ) (⟨1453699,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_7_124j7 n1057_7_125j7
private theorem n1057_6_62j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4905449,11059200,by decide,by decide⟩ : ℚ) (⟨1453699,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_7_124j8 n1057_7_125j8
private theorem n1057_6_62j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4905449,11059200,by decide,by decide⟩ : ℚ) (⟨1453699,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_7_124j10 n1057_7_125j10
private theorem n1057_7_126j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1453699,3276800,by decide,by decide⟩ : ℚ) (⟨314023841,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_7_126v (by simp) n1057_7_126t10
private theorem n1057_8_252j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1453699,3276800,by decide,by decide⟩ : ℚ) (⟨2512091483,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_8_252v (by simp) n1057_8_252t7
private theorem n1057_8_252j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1453699,3276800,by decide,by decide⟩ : ℚ) (⟨2512091483,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_8_252v (by simp) n1057_8_252t8
private theorem n1057_8_253j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2512091483,5662310400,by decide,by decide⟩ : ℚ) (⟨314023841,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_8_253v (by simp) n1057_8_253t7
private theorem n1057_8_253j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2512091483,5662310400,by decide,by decide⟩ : ℚ) (⟨314023841,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_8_253v (by simp) n1057_8_253t8
private theorem n1057_7_126j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1453699,3276800,by decide,by decide⟩ : ℚ) (⟨314023841,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_8_252j7 n1057_8_253j7
private theorem n1057_7_126j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1453699,3276800,by decide,by decide⟩ : ℚ) (⟨314023841,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_8_252j8 n1057_8_253j8
private theorem n1057_8_254j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨314023841,707788800,by decide,by decide⟩ : ℚ) (⟨93047763,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_8_254v (by simp) n1057_8_254t7
private theorem n1057_8_254j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨314023841,707788800,by decide,by decide⟩ : ℚ) (⟨93047763,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_8_254v (by simp) n1057_8_254t8
private theorem n1057_8_254j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨314023841,707788800,by decide,by decide⟩ : ℚ) (⟨93047763,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_8_254v (by simp) n1057_8_254t10
private theorem n1057_9_510j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨93047763,209715200,by decide,by decide⟩ : ℚ) (⟨20098711169,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_9_510v (by simp) n1057_9_510t7
private theorem n1057_9_510j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨93047763,209715200,by decide,by decide⟩ : ℚ) (⟨20098711169,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_9_510v (by simp) n1057_9_510t8
private theorem n1057_9_510j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨93047763,209715200,by decide,by decide⟩ : ℚ) (⟨20098711169,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_9_510v (by simp) n1057_9_510t10
private theorem n1057_9_511j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨20098711169,45298483200,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_9_511v (by simp) n1057_9_511t7
private theorem n1057_9_511j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨20098711169,45298483200,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_9_511v (by simp) n1057_9_511t8
private theorem n1057_9_511j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨20098711169,45298483200,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1057_9_511v (by simp) n1057_9_511t10
private theorem n1057_8_255j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨93047763,209715200,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_9_510j7 n1057_9_511j7
private theorem n1057_8_255j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨93047763,209715200,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_9_510j8 n1057_9_511j8
private theorem n1057_8_255j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨93047763,209715200,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_9_510j10 n1057_9_511j10
private theorem n1057_7_127j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨314023841,707788800,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_8_254j7 n1057_8_255j7
private theorem n1057_7_127j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨314023841,707788800,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_8_254j8 n1057_8_255j8
private theorem n1057_7_127j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨314023841,707788800,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_8_254j10 n1057_8_255j10
private theorem n1057_6_63j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1453699,3276800,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_7_126j7 n1057_7_127j7
private theorem n1057_6_63j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1453699,3276800,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_7_126j8 n1057_7_127j8
private theorem n1057_6_63j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨1453699,3276800,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_7_126j10 n1057_7_127j10
private theorem n1057_5_31j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4905449,11059200,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_6_62j7 n1057_6_63j7
private theorem n1057_5_31j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4905449,11059200,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_6_62j8 n1057_6_63j8
private theorem n1057_5_31j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨4905449,11059200,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_6_62j10 n1057_6_63j10
private theorem n1057_4_15j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨22703,51200,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_5_30j7 n1057_5_31j7
private theorem n1057_4_15j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨22703,51200,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_5_30j8 n1057_5_31j8
private theorem n1057_4_15j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨22703,51200,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_5_30j10 n1057_5_31j10
private theorem n1057_3_7j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76571,172800,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_4_14j7 n1057_4_15j7
private theorem n1057_3_7j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76571,172800,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_4_14j8 n1057_4_15j8
private theorem n1057_3_7j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨76571,172800,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_4_14j10 n1057_4_15j10
private theorem n1057_2_3j5 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨177,400,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1057_3_6j5 n1057_3_7j5
private theorem n1057_2_3j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨177,400,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_3_6j7 n1057_3_7j7
private theorem n1057_2_3j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨177,400,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_3_6j8 n1057_3_7j8
private theorem n1057_2_3j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨177,400,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_3_6j10 n1057_3_7j10
private theorem n1057_1_1j5 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2383,5400,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1057_2_2j5 n1057_2_3j5
private theorem n1057_1_1j6 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2383,5400,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1057_2_2j6 n1057_2_3j6
private theorem n1057_1_1j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2383,5400,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_2_2j7 n1057_2_3j7
private theorem n1057_1_1j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2383,5400,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_2_2j8 n1057_2_3j8
private theorem n1057_1_1j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨2383,5400,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_2_2j10 n1057_2_3j10
private theorem n1057_0_0j5 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1057_1_0j5 n1057_1_1j5
private theorem n1057_0_0j6 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1057_1_0j6 n1057_1_1j6
private theorem n1057_0_0j7 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1057_1_0j7 n1057_1_1j7
private theorem n1057_0_0j8 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1057_1_0j8 n1057_1_1j8
private theorem n1057_0_0j10 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1057_1_0j10 n1057_1_1j10
private theorem n1057_0_0j4 : SpanFeatureComponent (atomOwner ⟨1057,by decide⟩) 88 (⟨11,25,by decide,by decide⟩ : ℚ) (⟨599,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion95.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1057_valid endpointValue1058_valid endpointPass1057_4
theorem atomReplay1057 : Numerics.SpanFeatureBounds (atomOwner ⟨1057,by decide⟩) (atomSpan ⟨1057,by decide⟩) (atomLeft ⟨1057,by decide⟩) (atomRight ⟨1057,by decide⟩) := by
  have hs : atomSpan ⟨1057,by decide⟩ = 88 := by decide +kernel
  have hl : atomLeft ⟨1057,by decide⟩ = (⟨11,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1057,by decide⟩ = (⟨599,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1057_0_0j0
  · exact n1057_0_0j1
  · exact n1057_0_0j2
  · exact n1057_0_0j3
  · exact n1057_0_0j4
  · exact n1057_0_0j5
  · exact n1057_0_0j6
  · exact n1057_0_0j7
  · exact n1057_0_0j8
  · exact n1057_0_0j9
  · exact n1057_0_0j10
private theorem n1058_0_0j0 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨89,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_0_0v (by simp) n1058_0_0t0
private theorem n1058_0_0j1 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨89,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_0_0v (by simp) n1058_0_0t1
private theorem n1058_0_0j2 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨89,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_0_0v (by simp) n1058_0_0t2
private theorem n1058_0_0j3 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨89,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_0_0v (by simp) n1058_0_0t3
private theorem n1058_0_0j5 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨89,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_0_0v (by simp) n1058_0_0t5
private theorem n1058_0_0j9 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨89,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_0_0v (by simp) n1058_0_0t9
private theorem n1058_1_0j6 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨2401,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes88) n1058_1_0v (fun _ => activeSpan88) n1058_1_0t6
private theorem n1058_8_0j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨744425837,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_8_0v (by simp) n1058_8_0t7
private theorem n1058_8_0j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨744425837,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_8_0v (by simp) n1058_8_0t8
private theorem n1058_8_0j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨744425837,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_8_0v (by simp) n1058_8_0t10
private theorem n1058_8_1j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨744425837,1677721600,by decide,by decide⟩ : ℚ) (⟨2512486207,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_8_1v (by simp) n1058_8_1t7
private theorem n1058_8_1j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨744425837,1677721600,by decide,by decide⟩ : ℚ) (⟨2512486207,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_8_1v (by simp) n1058_8_1t8
private theorem n1058_8_1j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨744425837,1677721600,by decide,by decide⟩ : ℚ) (⟨2512486207,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_8_1v (by simp) n1058_8_1t10
private theorem n1058_7_0j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨2512486207,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1058_8_0j7 n1058_8_1j7
private theorem n1058_7_0j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨2512486207,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1058_8_0j8 n1058_8_1j8
private theorem n1058_7_0j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨2512486207,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1058_8_0j10 n1058_8_1j10
private theorem n1058_7_1j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨2512486207,5662310400,by decide,by decide⟩ : ℚ) (⟨11632333,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_7_1v (by simp) n1058_7_1t7
private theorem n1058_7_1j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨2512486207,5662310400,by decide,by decide⟩ : ℚ) (⟨11632333,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_7_1v (by simp) n1058_7_1t8
private theorem n1058_7_1j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨2512486207,5662310400,by decide,by decide⟩ : ℚ) (⟨11632333,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_7_1v (by simp) n1058_7_1t10
private theorem n1058_6_0j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨11632333,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1058_7_0j7 n1058_7_1j7
private theorem n1058_6_0j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨11632333,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1058_7_0j8 n1058_7_1j8
private theorem n1058_6_0j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨11632333,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1058_7_0j10 n1058_7_1j10
private theorem n1058_6_1j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨11632333,26214400,by decide,by decide⟩ : ℚ) (⟨39262159,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_6_1v (by simp) n1058_6_1t10
private theorem n1058_7_2j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨11632333,26214400,by decide,by decide⟩ : ℚ) (⟨2512681253,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_7_2v (by simp) n1058_7_2t7
private theorem n1058_7_2j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨11632333,26214400,by decide,by decide⟩ : ℚ) (⟨2512681253,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_7_2v (by simp) n1058_7_2t8
private theorem n1058_7_3j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨2512681253,5662310400,by decide,by decide⟩ : ℚ) (⟨39262159,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_7_3v (by simp) n1058_7_3t7
private theorem n1058_7_3j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨2512681253,5662310400,by decide,by decide⟩ : ℚ) (⟨39262159,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_7_3v (by simp) n1058_7_3t8
private theorem n1058_6_1j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨11632333,26214400,by decide,by decide⟩ : ℚ) (⟨39262159,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1058_7_2j7 n1058_7_3j7
private theorem n1058_6_1j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨11632333,26214400,by decide,by decide⟩ : ℚ) (⟨39262159,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1058_7_2j8 n1058_7_3j8
private theorem n1058_5_0j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨39262159,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1058_6_0j7 n1058_6_1j7
private theorem n1058_5_0j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨39262159,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1058_6_0j8 n1058_6_1j8
private theorem n1058_5_0j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨39262159,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1058_6_0j10 n1058_6_1j10
private theorem n1058_6_2j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨39262159,88473600,by decide,by decide⟩ : ℚ) (⟨314121349,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_6_2v (by simp) n1058_6_2t7
private theorem n1058_6_2j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨39262159,88473600,by decide,by decide⟩ : ℚ) (⟨314121349,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_6_2v (by simp) n1058_6_2t8
private theorem n1058_6_2j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨39262159,88473600,by decide,by decide⟩ : ℚ) (⟨314121349,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_6_2v (by simp) n1058_6_2t10
private theorem n1058_6_3j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨314121349,707788800,by decide,by decide⟩ : ℚ) (⟨181797,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_6_3v (by simp) n1058_6_3t7
private theorem n1058_6_3j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨314121349,707788800,by decide,by decide⟩ : ℚ) (⟨181797,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_6_3v (by simp) n1058_6_3t8
private theorem n1058_6_3j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨314121349,707788800,by decide,by decide⟩ : ℚ) (⟨181797,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_6_3v (by simp) n1058_6_3t10
private theorem n1058_5_1j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨39262159,88473600,by decide,by decide⟩ : ℚ) (⟨181797,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1058_6_2j7 n1058_6_3j7
private theorem n1058_5_1j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨39262159,88473600,by decide,by decide⟩ : ℚ) (⟨181797,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1058_6_2j8 n1058_6_3j8
private theorem n1058_5_1j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨39262159,88473600,by decide,by decide⟩ : ℚ) (⟨181797,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1058_6_2j10 n1058_6_3j10
private theorem n1058_4_0j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨181797,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1058_5_0j7 n1058_5_1j7
private theorem n1058_4_0j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨181797,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1058_5_0j8 n1058_5_1j8
private theorem n1058_4_0j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨181797,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1058_5_0j10 n1058_5_1j10
private theorem n1058_5_2j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨181797,409600,by decide,by decide⟩ : ℚ) (⟨39274037,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_5_2v (by simp) n1058_5_2t7
private theorem n1058_5_2j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨181797,409600,by decide,by decide⟩ : ℚ) (⟨39274037,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_5_2v (by simp) n1058_5_2t8
private theorem n1058_5_2j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨181797,409600,by decide,by decide⟩ : ℚ) (⟨39274037,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_5_2v (by simp) n1058_5_2t10
private theorem n1058_5_3j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨39274037,88473600,by decide,by decide⟩ : ℚ) (⟨613747,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_5_3v (by simp) n1058_5_3t7
private theorem n1058_5_3j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨39274037,88473600,by decide,by decide⟩ : ℚ) (⟨613747,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_5_3v (by simp) n1058_5_3t8
private theorem n1058_5_3j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨39274037,88473600,by decide,by decide⟩ : ℚ) (⟨613747,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_5_3v (by simp) n1058_5_3t10
private theorem n1058_4_1j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨181797,409600,by decide,by decide⟩ : ℚ) (⟨613747,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1058_5_2j7 n1058_5_3j7
private theorem n1058_4_1j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨181797,409600,by decide,by decide⟩ : ℚ) (⟨613747,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1058_5_2j8 n1058_5_3j8
private theorem n1058_4_1j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨181797,409600,by decide,by decide⟩ : ℚ) (⟨613747,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1058_5_2j10 n1058_5_3j10
private theorem n1058_3_0j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨613747,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1058_4_0j7 n1058_4_1j7
private theorem n1058_3_0j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨613747,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1058_4_0j8 n1058_4_1j8
private theorem n1058_3_0j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨613747,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1058_4_0j10 n1058_4_1j10
private theorem n1058_4_2j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨613747,1382400,by decide,by decide⟩ : ℚ) (⟨4911373,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_4_2v (by simp) n1058_4_2t7
private theorem n1058_4_2j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨613747,1382400,by decide,by decide⟩ : ℚ) (⟨4911373,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_4_2v (by simp) n1058_4_2t8
private theorem n1058_4_2j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨613747,1382400,by decide,by decide⟩ : ℚ) (⟨4911373,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_4_2v (by simp) n1058_4_2t10
private theorem n1058_4_3j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨4911373,11059200,by decide,by decide⟩ : ℚ) (⟨2843,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_4_3v (by simp) n1058_4_3t7
private theorem n1058_4_3j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨4911373,11059200,by decide,by decide⟩ : ℚ) (⟨2843,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_4_3v (by simp) n1058_4_3t8
private theorem n1058_4_3j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨4911373,11059200,by decide,by decide⟩ : ℚ) (⟨2843,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_4_3v (by simp) n1058_4_3t10
private theorem n1058_3_1j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨613747,1382400,by decide,by decide⟩ : ℚ) (⟨2843,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1058_4_2j7 n1058_4_3j7
private theorem n1058_3_1j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨613747,1382400,by decide,by decide⟩ : ℚ) (⟨2843,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1058_4_2j8 n1058_4_3j8
private theorem n1058_3_1j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨613747,1382400,by decide,by decide⟩ : ℚ) (⟨2843,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1058_4_2j10 n1058_4_3j10
private theorem n1058_2_0j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨2843,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1058_3_0j7 n1058_3_1j7
private theorem n1058_2_0j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨2843,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1058_3_0j8 n1058_3_1j8
private theorem n1058_2_0j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨2843,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1058_3_0j10 n1058_3_1j10
private theorem n1058_2_1j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨2843,6400,by decide,by decide⟩ : ℚ) (⟨2401,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_2_1v (by simp) n1058_2_1t10
private theorem n1058_3_2j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨2843,6400,by decide,by decide⟩ : ℚ) (⟨614393,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_3_2v (by simp) n1058_3_2t7
private theorem n1058_3_2j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨2843,6400,by decide,by decide⟩ : ℚ) (⟨614393,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_3_2v (by simp) n1058_3_2t8
private theorem n1058_3_3j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨614393,1382400,by decide,by decide⟩ : ℚ) (⟨2401,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_3_3v (by simp) n1058_3_3t7
private theorem n1058_3_3j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨614393,1382400,by decide,by decide⟩ : ℚ) (⟨2401,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_3_3v (by simp) n1058_3_3t8
private theorem n1058_2_1j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨2843,6400,by decide,by decide⟩ : ℚ) (⟨2401,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1058_3_2j7 n1058_3_3j7
private theorem n1058_2_1j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨2843,6400,by decide,by decide⟩ : ℚ) (⟨2401,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1058_3_2j8 n1058_3_3j8
private theorem n1058_1_0j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨2401,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1058_2_0j7 n1058_2_1j7
private theorem n1058_1_0j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨2401,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1058_2_0j8 n1058_2_1j8
private theorem n1058_1_0j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨2401,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1058_2_0j10 n1058_2_1j10
private theorem n1058_1_1j6 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨2401,5400,by decide,by decide⟩ : ℚ) (⟨89,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes88) n1058_1_1v (fun _ => activeSpan88) n1058_1_1t6
private theorem n1058_1_1j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨2401,5400,by decide,by decide⟩ : ℚ) (⟨89,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_1_1v (by simp) n1058_1_1t7
private theorem n1058_1_1j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨2401,5400,by decide,by decide⟩ : ℚ) (⟨89,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_1_1v (by simp) n1058_1_1t8
private theorem n1058_1_1j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨2401,5400,by decide,by decide⟩ : ℚ) (⟨89,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1058_1_1v (by simp) n1058_1_1t10
private theorem n1058_0_0j6 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨89,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1058_1_0j6 n1058_1_1j6
private theorem n1058_0_0j7 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨89,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1058_1_0j7 n1058_1_1j7
private theorem n1058_0_0j8 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨89,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1058_1_0j8 n1058_1_1j8
private theorem n1058_0_0j10 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨89,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1058_1_0j10 n1058_1_1j10
private theorem n1058_0_0j4 : SpanFeatureComponent (atomOwner ⟨1058,by decide⟩) 88 (⟨599,1350,by decide,by decide⟩ : ℚ) (⟨89,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion95.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1058_valid endpointValue1059_valid endpointPass1058_4
theorem atomReplay1058 : Numerics.SpanFeatureBounds (atomOwner ⟨1058,by decide⟩) (atomSpan ⟨1058,by decide⟩) (atomLeft ⟨1058,by decide⟩) (atomRight ⟨1058,by decide⟩) := by
  have hs : atomSpan ⟨1058,by decide⟩ = 88 := by decide +kernel
  have hl : atomLeft ⟨1058,by decide⟩ = (⟨599,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1058,by decide⟩ = (⟨89,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1058_0_0j0
  · exact n1058_0_0j1
  · exact n1058_0_0j2
  · exact n1058_0_0j3
  · exact n1058_0_0j4
  · exact n1058_0_0j5
  · exact n1058_0_0j6
  · exact n1058_0_0j7
  · exact n1058_0_0j8
  · exact n1058_0_0j9
  · exact n1058_0_0j10
private theorem n1059_0_0j0 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨89,200,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_0_0v (by simp) n1059_0_0t0
private theorem n1059_0_0j1 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨89,200,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_0_0v (by simp) n1059_0_0t1
private theorem n1059_0_0j2 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨89,200,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_0_0v (by simp) n1059_0_0t2
private theorem n1059_0_0j3 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨89,200,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_0_0v (by simp) n1059_0_0t3
private theorem n1059_0_0j6 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨89,200,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes89) n1059_0_0v (fun _ => activeSpan89) n1059_0_0t6
private theorem n1059_0_0j9 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨89,200,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_0_0v (by simp) n1059_0_0t9
private theorem n1059_1_0j5 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨89,200,by decide,by decide⟩ : ℚ) (⟨481,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_1_0v (by simp) n1059_1_0t5
private theorem n1059_1_0j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨89,200,by decide,by decide⟩ : ℚ) (⟨481,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_1_0v (by simp) n1059_1_0t7
private theorem n1059_1_0j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨89,200,by decide,by decide⟩ : ℚ) (⟨481,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_1_0v (by simp) n1059_1_0t8
private theorem n1059_1_0j10 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨89,200,by decide,by decide⟩ : ℚ) (⟨481,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_1_0v (by simp) n1059_1_0t10
private theorem n1059_1_1j5 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨481,1080,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_1_1v (by simp) n1059_1_1t5
private theorem n1059_2_2j10 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨481,1080,by decide,by decide⟩ : ℚ) (⟨2853,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_2_2v (by simp) n1059_2_2t10
private theorem n1059_3_4j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨481,1080,by decide,by decide⟩ : ℚ) (⟨615943,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_3_4v (by simp) n1059_3_4t7
private theorem n1059_3_4j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨481,1080,by decide,by decide⟩ : ℚ) (⟨615943,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_3_4v (by simp) n1059_3_4t8
private theorem n1059_3_5j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨615943,1382400,by decide,by decide⟩ : ℚ) (⟨2853,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_3_5v (by simp) n1059_3_5t7
private theorem n1059_3_5j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨615943,1382400,by decide,by decide⟩ : ℚ) (⟨2853,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_3_5v (by simp) n1059_3_5t8
private theorem n1059_2_2j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨481,1080,by decide,by decide⟩ : ℚ) (⟨2853,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1059_3_4j7 n1059_3_5j7
private theorem n1059_2_2j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨481,1080,by decide,by decide⟩ : ℚ) (⟨2853,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1059_3_4j8 n1059_3_5j8
private theorem n1059_3_6j10 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨2853,6400,by decide,by decide⟩ : ℚ) (⟨616589,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_3_6v (by simp) n1059_3_6t10
private theorem n1059_4_12j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨2853,6400,by decide,by decide⟩ : ℚ) (⟨986263,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_4_12v (by simp) n1059_4_12t7
private theorem n1059_4_12j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨2853,6400,by decide,by decide⟩ : ℚ) (⟨986263,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_4_12v (by simp) n1059_4_12t8
private theorem n1059_4_13j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨986263,2211840,by decide,by decide⟩ : ℚ) (⟨616589,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_4_13v (by simp) n1059_4_13t7
private theorem n1059_4_13j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨986263,2211840,by decide,by decide⟩ : ℚ) (⟨616589,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_4_13v (by simp) n1059_4_13t8
private theorem n1059_3_6j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨2853,6400,by decide,by decide⟩ : ℚ) (⟨616589,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1059_4_12j7 n1059_4_13j7
private theorem n1059_3_6j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨2853,6400,by decide,by decide⟩ : ℚ) (⟨616589,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1059_4_12j8 n1059_4_13j8
private theorem n1059_4_14j10 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨616589,1382400,by decide,by decide⟩ : ℚ) (⟨182747,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_4_14v (by simp) n1059_4_14t10
private theorem n1059_5_28j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨616589,1382400,by decide,by decide⟩ : ℚ) (⟨39467467,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_5_28v (by simp) n1059_5_28t7
private theorem n1059_5_28j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨616589,1382400,by decide,by decide⟩ : ℚ) (⟨39467467,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_5_28v (by simp) n1059_5_28t8
private theorem n1059_5_29j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨39467467,88473600,by decide,by decide⟩ : ℚ) (⟨182747,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_5_29v (by simp) n1059_5_29t7
private theorem n1059_5_29j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨39467467,88473600,by decide,by decide⟩ : ℚ) (⟨182747,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_5_29v (by simp) n1059_5_29t8
private theorem n1059_4_14j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨616589,1382400,by decide,by decide⟩ : ℚ) (⟨182747,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1059_5_28j7 n1059_5_29j7
private theorem n1059_4_14j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨616589,1382400,by decide,by decide⟩ : ℚ) (⟨182747,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1059_5_28j8 n1059_5_29j8
private theorem n1059_5_30j10 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨182747,409600,by decide,by decide⟩ : ℚ) (⟨7895869,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_5_30v (by simp) n1059_5_30t10
private theorem n1059_6_60j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨182747,409600,by decide,by decide⟩ : ℚ) (⟨315810683,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_6_60v (by simp) n1059_6_60t7
private theorem n1059_6_60j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨182747,409600,by decide,by decide⟩ : ℚ) (⟨315810683,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_6_60v (by simp) n1059_6_60t8
private theorem n1059_6_61j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨315810683,707788800,by decide,by decide⟩ : ℚ) (⟨7895869,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_6_61v (by simp) n1059_6_61t7
private theorem n1059_6_61j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨315810683,707788800,by decide,by decide⟩ : ℚ) (⟨7895869,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_6_61v (by simp) n1059_6_61t8
private theorem n1059_5_30j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨182747,409600,by decide,by decide⟩ : ℚ) (⟨7895869,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1059_6_60j7 n1059_6_61j7
private theorem n1059_5_30j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨182747,409600,by decide,by decide⟩ : ℚ) (⟨7895869,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1059_6_60j8 n1059_6_61j8
private theorem n1059_6_62j10 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨7895869,17694720,by decide,by decide⟩ : ℚ) (⟨11698483,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_6_62v (by simp) n1059_6_62t10
private theorem n1059_7_124j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨7895869,17694720,by decide,by decide⟩ : ℚ) (⟨2526775003,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_7_124v (by simp) n1059_7_124t7
private theorem n1059_7_124j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨7895869,17694720,by decide,by decide⟩ : ℚ) (⟨2526775003,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_7_124v (by simp) n1059_7_124t8
private theorem n1059_7_125j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨2526775003,5662310400,by decide,by decide⟩ : ℚ) (⟨11698483,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_7_125v (by simp) n1059_7_125t7
private theorem n1059_7_125j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨2526775003,5662310400,by decide,by decide⟩ : ℚ) (⟨11698483,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_7_125v (by simp) n1059_7_125t8
private theorem n1059_6_62j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨7895869,17694720,by decide,by decide⟩ : ℚ) (⟨11698483,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1059_7_124j7 n1059_7_125j7
private theorem n1059_6_62j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨7895869,17694720,by decide,by decide⟩ : ℚ) (⟨11698483,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1059_7_124j8 n1059_7_125j8
private theorem n1059_7_126j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨11698483,26214400,by decide,by decide⟩ : ℚ) (⟨2526970049,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_7_126v (by simp) n1059_7_126t7
private theorem n1059_7_126j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨11698483,26214400,by decide,by decide⟩ : ℚ) (⟨2526970049,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_7_126v (by simp) n1059_7_126t8
private theorem n1059_7_126j10 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨11698483,26214400,by decide,by decide⟩ : ℚ) (⟨2526970049,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_7_126v (by simp) n1059_7_126t10
private theorem n1059_8_254j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨2526970049,5662310400,by decide,by decide⟩ : ℚ) (⟨748746387,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_8_254v (by simp) n1059_8_254t7
private theorem n1059_8_254j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨2526970049,5662310400,by decide,by decide⟩ : ℚ) (⟨748746387,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_8_254v (by simp) n1059_8_254t8
private theorem n1059_8_254j10 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨2526970049,5662310400,by decide,by decide⟩ : ℚ) (⟨748746387,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_8_254v (by simp) n1059_8_254t10
private theorem n1059_8_255j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨748746387,1677721600,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_8_255v (by simp) n1059_8_255t7
private theorem n1059_8_255j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨748746387,1677721600,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_8_255v (by simp) n1059_8_255t8
private theorem n1059_8_255j10 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨748746387,1677721600,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1059_8_255v (by simp) n1059_8_255t10
private theorem n1059_7_127j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨2526970049,5662310400,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1059_8_254j7 n1059_8_255j7
private theorem n1059_7_127j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨2526970049,5662310400,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1059_8_254j8 n1059_8_255j8
private theorem n1059_7_127j10 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨2526970049,5662310400,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1059_8_254j10 n1059_8_255j10
private theorem n1059_6_63j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨11698483,26214400,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1059_7_126j7 n1059_7_127j7
private theorem n1059_6_63j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨11698483,26214400,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1059_7_126j8 n1059_7_127j8
private theorem n1059_6_63j10 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨11698483,26214400,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1059_7_126j10 n1059_7_127j10
private theorem n1059_5_31j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨7895869,17694720,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1059_6_62j7 n1059_6_63j7
private theorem n1059_5_31j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨7895869,17694720,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1059_6_62j8 n1059_6_63j8
private theorem n1059_5_31j10 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨7895869,17694720,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1059_6_62j10 n1059_6_63j10
private theorem n1059_4_15j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨182747,409600,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1059_5_30j7 n1059_5_31j7
private theorem n1059_4_15j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨182747,409600,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1059_5_30j8 n1059_5_31j8
private theorem n1059_4_15j10 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨182747,409600,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1059_5_30j10 n1059_5_31j10
private theorem n1059_3_7j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨616589,1382400,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1059_4_14j7 n1059_4_15j7
private theorem n1059_3_7j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨616589,1382400,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1059_4_14j8 n1059_4_15j8
private theorem n1059_3_7j10 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨616589,1382400,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1059_4_14j10 n1059_4_15j10
private theorem n1059_2_3j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨2853,6400,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1059_3_6j7 n1059_3_7j7
private theorem n1059_2_3j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨2853,6400,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1059_3_6j8 n1059_3_7j8
private theorem n1059_2_3j10 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨2853,6400,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1059_3_6j10 n1059_3_7j10
private theorem n1059_1_1j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨481,1080,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1059_2_2j7 n1059_2_3j7
private theorem n1059_1_1j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨481,1080,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1059_2_2j8 n1059_2_3j8
private theorem n1059_1_1j10 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨481,1080,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1059_2_2j10 n1059_2_3j10
private theorem n1059_0_0j5 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨89,200,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1059_1_0j5 n1059_1_1j5
private theorem n1059_0_0j7 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨89,200,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1059_1_0j7 n1059_1_1j7
private theorem n1059_0_0j8 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨89,200,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1059_1_0j8 n1059_1_1j8
private theorem n1059_0_0j10 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨89,200,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1059_1_0j10 n1059_1_1j10
private theorem n1059_0_0j4 : SpanFeatureComponent (atomOwner ⟨1059,by decide⟩) 89 (⟨89,200,by decide,by decide⟩ : ℚ) (⟨241,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion96.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1059_valid endpointValue1060_valid endpointPass1059_4
theorem atomReplay1059 : Numerics.SpanFeatureBounds (atomOwner ⟨1059,by decide⟩) (atomSpan ⟨1059,by decide⟩) (atomLeft ⟨1059,by decide⟩) (atomRight ⟨1059,by decide⟩) := by
  have hs : atomSpan ⟨1059,by decide⟩ = 89 := by decide +kernel
  have hl : atomLeft ⟨1059,by decide⟩ = (⟨89,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1059,by decide⟩ = (⟨241,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1059_0_0j0
  · exact n1059_0_0j1
  · exact n1059_0_0j2
  · exact n1059_0_0j3
  · exact n1059_0_0j4
  · exact n1059_0_0j5
  · exact n1059_0_0j6
  · exact n1059_0_0j7
  · exact n1059_0_0j8
  · exact n1059_0_0j9
  · exact n1059_0_0j10
private theorem n1060_0_0j0 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_0_0v (by simp) n1060_0_0t0
private theorem n1060_0_0j1 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_0_0v (by simp) n1060_0_0t1
private theorem n1060_0_0j2 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_0_0v (by simp) n1060_0_0t2
private theorem n1060_0_0j3 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_0_0v (by simp) n1060_0_0t3
private theorem n1060_0_0j9 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_0_0v (by simp) n1060_0_0t9
private theorem n1060_1_0j5 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨2423,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_1_0v (by simp) n1060_1_0t5
private theorem n1060_3_0j6 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨77221,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes89) n1060_3_0v (fun _ => activeSpan89) n1060_3_0t6
private theorem n1060_9_0j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨20216938879,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_9_0v (by simp) n1060_9_0t7
private theorem n1060_9_0j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨20216938879,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_9_0v (by simp) n1060_9_0t8
private theorem n1060_9_0j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨20216938879,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_9_0v (by simp) n1060_9_0t10
private theorem n1060_9_1j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨20216938879,45298483200,by decide,by decide⟩ : ℚ) (⟨18719753,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_9_1v (by simp) n1060_9_1t7
private theorem n1060_9_1j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨20216938879,45298483200,by decide,by decide⟩ : ℚ) (⟨18719753,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_9_1v (by simp) n1060_9_1t8
private theorem n1060_9_1j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨20216938879,45298483200,by decide,by decide⟩ : ℚ) (⟨18719753,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_9_1v (by simp) n1060_9_1t10
private theorem n1060_8_0j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨18719753,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_9_0j7 n1060_9_1j7
private theorem n1060_8_0j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨18719753,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_9_0j8 n1060_9_1j8
private theorem n1060_8_0j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨18719753,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_9_0j10 n1060_9_1j10
private theorem n1060_8_1j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨18719753,41943040,by decide,by decide⟩ : ℚ) (⟨315908191,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_8_1v (by simp) n1060_8_1t7
private theorem n1060_8_1j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨18719753,41943040,by decide,by decide⟩ : ℚ) (⟨315908191,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_8_1v (by simp) n1060_8_1t8
private theorem n1060_8_1j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨18719753,41943040,by decide,by decide⟩ : ℚ) (⟨315908191,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_8_1v (by simp) n1060_8_1t10
private theorem n1060_7_0j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨315908191,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_8_0j7 n1060_8_1j7
private theorem n1060_7_0j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨315908191,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_8_0j8 n1060_8_1j8
private theorem n1060_7_0j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨315908191,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_8_0j10 n1060_8_1j10
private theorem n1060_7_1j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨315908191,707788800,by decide,by decide⟩ : ℚ) (⟨1462653,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_7_1v (by simp) n1060_7_1t10
private theorem n1060_8_2j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨315908191,707788800,by decide,by decide⟩ : ℚ) (⟨2527364773,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_8_2v (by simp) n1060_8_2t7
private theorem n1060_8_2j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨315908191,707788800,by decide,by decide⟩ : ℚ) (⟨2527364773,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_8_2v (by simp) n1060_8_2t8
private theorem n1060_8_3j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨2527364773,5662310400,by decide,by decide⟩ : ℚ) (⟨1462653,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_8_3v (by simp) n1060_8_3t7
private theorem n1060_8_3j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨2527364773,5662310400,by decide,by decide⟩ : ℚ) (⟨1462653,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_8_3v (by simp) n1060_8_3t8
private theorem n1060_7_1j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨315908191,707788800,by decide,by decide⟩ : ℚ) (⟨1462653,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_8_2j7 n1060_8_3j7
private theorem n1060_7_1j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨315908191,707788800,by decide,by decide⟩ : ℚ) (⟨1462653,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_8_2j8 n1060_8_3j8
private theorem n1060_6_0j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨1462653,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_7_0j7 n1060_7_1j7
private theorem n1060_6_0j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨1462653,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_7_0j8 n1060_7_1j8
private theorem n1060_6_0j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨1462653,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_7_0j10 n1060_7_1j10
private theorem n1060_6_1j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨1462653,3276800,by decide,by decide⟩ : ℚ) (⟨4937239,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_6_1v (by simp) n1060_6_1t10
private theorem n1060_7_2j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨1462653,3276800,by decide,by decide⟩ : ℚ) (⟨63191617,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_7_2v (by simp) n1060_7_2t7
private theorem n1060_7_2j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨1462653,3276800,by decide,by decide⟩ : ℚ) (⟨63191617,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_7_2v (by simp) n1060_7_2t8
private theorem n1060_7_3j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨63191617,141557760,by decide,by decide⟩ : ℚ) (⟨4937239,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_7_3v (by simp) n1060_7_3t7
private theorem n1060_7_3j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨63191617,141557760,by decide,by decide⟩ : ℚ) (⟨4937239,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_7_3v (by simp) n1060_7_3t8
private theorem n1060_6_1j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨1462653,3276800,by decide,by decide⟩ : ℚ) (⟨4937239,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_7_2j7 n1060_7_3j7
private theorem n1060_6_1j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨1462653,3276800,by decide,by decide⟩ : ℚ) (⟨4937239,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_7_2j8 n1060_7_3j8
private theorem n1060_5_0j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨4937239,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_6_0j7 n1060_6_1j7
private theorem n1060_5_0j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨4937239,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_6_0j8 n1060_6_1j8
private theorem n1060_5_0j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨4937239,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_6_0j10 n1060_6_1j10
private theorem n1060_6_2j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4937239,11059200,by decide,by decide⟩ : ℚ) (⟨39504277,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_6_2v (by simp) n1060_6_2t7
private theorem n1060_6_2j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4937239,11059200,by decide,by decide⟩ : ℚ) (⟨39504277,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_6_2v (by simp) n1060_6_2t8
private theorem n1060_6_2j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4937239,11059200,by decide,by decide⟩ : ℚ) (⟨39504277,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_6_2v (by simp) n1060_6_2t10
private theorem n1060_6_3j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨39504277,88473600,by decide,by decide⟩ : ℚ) (⟨4573,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_6_3v (by simp) n1060_6_3t7
private theorem n1060_6_3j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨39504277,88473600,by decide,by decide⟩ : ℚ) (⟨4573,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_6_3v (by simp) n1060_6_3t8
private theorem n1060_6_3j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨39504277,88473600,by decide,by decide⟩ : ℚ) (⟨4573,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_6_3v (by simp) n1060_6_3t10
private theorem n1060_5_1j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4937239,11059200,by decide,by decide⟩ : ℚ) (⟨4573,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_6_2j7 n1060_6_3j7
private theorem n1060_5_1j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4937239,11059200,by decide,by decide⟩ : ℚ) (⟨4573,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_6_2j8 n1060_6_3j8
private theorem n1060_5_1j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4937239,11059200,by decide,by decide⟩ : ℚ) (⟨4573,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_6_2j10 n1060_6_3j10
private theorem n1060_4_0j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨4573,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_5_0j7 n1060_5_1j7
private theorem n1060_4_0j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨4573,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_5_0j8 n1060_5_1j8
private theorem n1060_4_0j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨4573,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_5_0j10 n1060_5_1j10
private theorem n1060_5_2j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4573,10240,by decide,by decide⟩ : ℚ) (⟨4940477,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_5_2v (by simp) n1060_5_2t7
private theorem n1060_5_2j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4573,10240,by decide,by decide⟩ : ℚ) (⟨4940477,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_5_2v (by simp) n1060_5_2t8
private theorem n1060_5_2j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4573,10240,by decide,by decide⟩ : ℚ) (⟨4940477,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_5_2v (by simp) n1060_5_2t10
private theorem n1060_5_3j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4940477,11059200,by decide,by decide⟩ : ℚ) (⟨77221,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_5_3v (by simp) n1060_5_3t7
private theorem n1060_5_3j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4940477,11059200,by decide,by decide⟩ : ℚ) (⟨77221,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_5_3v (by simp) n1060_5_3t8
private theorem n1060_5_3j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4940477,11059200,by decide,by decide⟩ : ℚ) (⟨77221,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_5_3v (by simp) n1060_5_3t10
private theorem n1060_4_1j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4573,10240,by decide,by decide⟩ : ℚ) (⟨77221,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_5_2j7 n1060_5_3j7
private theorem n1060_4_1j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4573,10240,by decide,by decide⟩ : ℚ) (⟨77221,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_5_2j8 n1060_5_3j8
private theorem n1060_4_1j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4573,10240,by decide,by decide⟩ : ℚ) (⟨77221,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_5_2j10 n1060_5_3j10
private theorem n1060_3_0j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨77221,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_4_0j7 n1060_4_1j7
private theorem n1060_3_0j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨77221,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_4_0j8 n1060_4_1j8
private theorem n1060_3_0j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨77221,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_4_0j10 n1060_4_1j10
private theorem n1060_3_1j6 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨77221,172800,by decide,by decide⟩ : ℚ) (⟨179,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes89) n1060_3_1v (fun _ => activeSpan89) n1060_3_1t6
private theorem n1060_4_2j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨77221,172800,by decide,by decide⟩ : ℚ) (⟨618193,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_4_2v (by simp) n1060_4_2t7
private theorem n1060_4_2j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨77221,172800,by decide,by decide⟩ : ℚ) (⟨618193,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_4_2v (by simp) n1060_4_2t8
private theorem n1060_4_2j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨77221,172800,by decide,by decide⟩ : ℚ) (⟨618193,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_4_2v (by simp) n1060_4_2t10
private theorem n1060_4_3j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨618193,1382400,by decide,by decide⟩ : ℚ) (⟨179,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_4_3v (by simp) n1060_4_3t7
private theorem n1060_4_3j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨618193,1382400,by decide,by decide⟩ : ℚ) (⟨179,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_4_3v (by simp) n1060_4_3t8
private theorem n1060_4_3j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨618193,1382400,by decide,by decide⟩ : ℚ) (⟨179,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_4_3v (by simp) n1060_4_3t10
private theorem n1060_3_1j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨77221,172800,by decide,by decide⟩ : ℚ) (⟨179,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_4_2j7 n1060_4_3j7
private theorem n1060_3_1j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨77221,172800,by decide,by decide⟩ : ℚ) (⟨179,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_4_2j8 n1060_4_3j8
private theorem n1060_3_1j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨77221,172800,by decide,by decide⟩ : ℚ) (⟨179,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_4_2j10 n1060_4_3j10
private theorem n1060_2_0j6 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨179,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1060_3_0j6 n1060_3_1j6
private theorem n1060_2_0j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨179,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_3_0j7 n1060_3_1j7
private theorem n1060_2_0j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨179,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_3_0j8 n1060_3_1j8
private theorem n1060_2_0j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨179,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_3_0j10 n1060_3_1j10
private theorem n1060_2_1j6 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨179,400,by decide,by decide⟩ : ℚ) (⟨2423,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes89) n1060_2_1v (fun _ => activeSpan89) n1060_2_1t6
private theorem n1060_3_2j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨179,400,by decide,by decide⟩ : ℚ) (⟨15487,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_3_2v (by simp) n1060_3_2t7
private theorem n1060_3_2j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨179,400,by decide,by decide⟩ : ℚ) (⟨15487,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_3_2v (by simp) n1060_3_2t8
private theorem n1060_3_2j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨179,400,by decide,by decide⟩ : ℚ) (⟨15487,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_3_2v (by simp) n1060_3_2t10
private theorem n1060_3_3j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨15487,34560,by decide,by decide⟩ : ℚ) (⟨2423,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_3_3v (by simp) n1060_3_3t7
private theorem n1060_3_3j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨15487,34560,by decide,by decide⟩ : ℚ) (⟨2423,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_3_3v (by simp) n1060_3_3t8
private theorem n1060_3_3j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨15487,34560,by decide,by decide⟩ : ℚ) (⟨2423,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_3_3v (by simp) n1060_3_3t10
private theorem n1060_2_1j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨179,400,by decide,by decide⟩ : ℚ) (⟨2423,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_3_2j7 n1060_3_3j7
private theorem n1060_2_1j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨179,400,by decide,by decide⟩ : ℚ) (⟨2423,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_3_2j8 n1060_3_3j8
private theorem n1060_2_1j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨179,400,by decide,by decide⟩ : ℚ) (⟨2423,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_3_2j10 n1060_3_3j10
private theorem n1060_1_0j6 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨2423,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1060_2_0j6 n1060_2_1j6
private theorem n1060_1_0j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨2423,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_2_0j7 n1060_2_1j7
private theorem n1060_1_0j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨2423,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_2_0j8 n1060_2_1j8
private theorem n1060_1_0j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨2423,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_2_0j10 n1060_2_1j10
private theorem n1060_2_2j5 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨2423,5400,by decide,by decide⟩ : ℚ) (⟨607,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_2_2v (by simp) n1060_2_2t5
private theorem n1060_2_2j6 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨2423,5400,by decide,by decide⟩ : ℚ) (⟨607,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes89) n1060_2_2v (fun _ => activeSpan89) n1060_2_2t6
private theorem n1060_3_4j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨2423,5400,by decide,by decide⟩ : ℚ) (⟨115,256,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_3_4v (by simp) n1060_3_4t7
private theorem n1060_3_4j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨2423,5400,by decide,by decide⟩ : ℚ) (⟨115,256,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_3_4v (by simp) n1060_3_4t8
private theorem n1060_3_4j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨2423,5400,by decide,by decide⟩ : ℚ) (⟨115,256,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_3_4v (by simp) n1060_3_4t10
private theorem n1060_4_10j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨115,256,by decide,by decide⟩ : ℚ) (⟨124261,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_4_10v (by simp) n1060_4_10t7
private theorem n1060_4_10j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨115,256,by decide,by decide⟩ : ℚ) (⟨124261,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_4_10v (by simp) n1060_4_10t8
private theorem n1060_4_10j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨115,256,by decide,by decide⟩ : ℚ) (⟨124261,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_4_10v (by simp) n1060_4_10t10
private theorem n1060_4_11j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨124261,276480,by decide,by decide⟩ : ℚ) (⟨607,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_4_11v (by simp) n1060_4_11t7
private theorem n1060_4_11j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨124261,276480,by decide,by decide⟩ : ℚ) (⟨607,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_4_11v (by simp) n1060_4_11t8
private theorem n1060_4_11j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨124261,276480,by decide,by decide⟩ : ℚ) (⟨607,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_4_11v (by simp) n1060_4_11t10
private theorem n1060_3_5j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨115,256,by decide,by decide⟩ : ℚ) (⟨607,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_4_10j7 n1060_4_11j7
private theorem n1060_3_5j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨115,256,by decide,by decide⟩ : ℚ) (⟨607,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_4_10j8 n1060_4_11j8
private theorem n1060_3_5j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨115,256,by decide,by decide⟩ : ℚ) (⟨607,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_4_10j10 n1060_4_11j10
private theorem n1060_2_2j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨2423,5400,by decide,by decide⟩ : ℚ) (⟨607,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_3_4j7 n1060_3_5j7
private theorem n1060_2_2j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨2423,5400,by decide,by decide⟩ : ℚ) (⟨607,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_3_4j8 n1060_3_5j8
private theorem n1060_2_2j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨2423,5400,by decide,by decide⟩ : ℚ) (⟨607,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_3_4j10 n1060_3_5j10
private theorem n1060_2_3j5 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨607,1350,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_2_3v (by simp) n1060_2_3t5
private theorem n1060_2_3j6 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨607,1350,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes89) n1060_2_3v (fun _ => activeSpan89) n1060_2_3t6
private theorem n1060_4_12j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨607,1350,by decide,by decide⟩ : ℚ) (⟨23029,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_4_12v (by simp) n1060_4_12t7
private theorem n1060_4_12j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨607,1350,by decide,by decide⟩ : ℚ) (⟨23029,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_4_12v (by simp) n1060_4_12t8
private theorem n1060_4_12j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨607,1350,by decide,by decide⟩ : ℚ) (⟨23029,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_4_12v (by simp) n1060_4_12t10
private theorem n1060_5_26j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨23029,51200,by decide,by decide⟩ : ℚ) (⟨994993,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_5_26v (by simp) n1060_5_26t7
private theorem n1060_5_26j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨23029,51200,by decide,by decide⟩ : ℚ) (⟨994993,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_5_26v (by simp) n1060_5_26t8
private theorem n1060_5_26j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨23029,51200,by decide,by decide⟩ : ℚ) (⟨994993,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_5_26v (by simp) n1060_5_26t10
private theorem n1060_5_27j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨994993,2211840,by decide,by decide⟩ : ℚ) (⟨77743,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_5_27v (by simp) n1060_5_27t7
private theorem n1060_5_27j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨994993,2211840,by decide,by decide⟩ : ℚ) (⟨77743,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_5_27v (by simp) n1060_5_27t8
private theorem n1060_5_27j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨994993,2211840,by decide,by decide⟩ : ℚ) (⟨77743,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_5_27v (by simp) n1060_5_27t10
private theorem n1060_4_13j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨23029,51200,by decide,by decide⟩ : ℚ) (⟨77743,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_5_26j7 n1060_5_27j7
private theorem n1060_4_13j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨23029,51200,by decide,by decide⟩ : ℚ) (⟨77743,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_5_26j8 n1060_5_27j8
private theorem n1060_4_13j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨23029,51200,by decide,by decide⟩ : ℚ) (⟨77743,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_5_26j10 n1060_5_27j10
private theorem n1060_3_6j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨607,1350,by decide,by decide⟩ : ℚ) (⟨77743,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_4_12j7 n1060_4_13j7
private theorem n1060_3_6j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨607,1350,by decide,by decide⟩ : ℚ) (⟨77743,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_4_12j8 n1060_4_13j8
private theorem n1060_3_6j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨607,1350,by decide,by decide⟩ : ℚ) (⟨77743,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_4_12j10 n1060_4_13j10
private theorem n1060_5_28j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨77743,172800,by decide,by decide⟩ : ℚ) (⟨184297,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_5_28v (by simp) n1060_5_28t7
private theorem n1060_5_28j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨77743,172800,by decide,by decide⟩ : ℚ) (⟨184297,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_5_28v (by simp) n1060_5_28t8
private theorem n1060_5_28j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨77743,172800,by decide,by decide⟩ : ℚ) (⟨184297,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_5_28v (by simp) n1060_5_28t10
private theorem n1060_6_58j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨184297,409600,by decide,by decide⟩ : ℚ) (⟨7961929,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_6_58v (by simp) n1060_6_58t7
private theorem n1060_6_58j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨184297,409600,by decide,by decide⟩ : ℚ) (⟨7961929,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_6_58v (by simp) n1060_6_58t8
private theorem n1060_6_58j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨184297,409600,by decide,by decide⟩ : ℚ) (⟨7961929,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_6_58v (by simp) n1060_6_58t10
private theorem n1060_6_59j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨7961929,17694720,by decide,by decide⟩ : ℚ) (⟨124409,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_6_59v (by simp) n1060_6_59t7
private theorem n1060_6_59j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨7961929,17694720,by decide,by decide⟩ : ℚ) (⟨124409,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_6_59v (by simp) n1060_6_59t8
private theorem n1060_6_59j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨7961929,17694720,by decide,by decide⟩ : ℚ) (⟨124409,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_6_59v (by simp) n1060_6_59t10
private theorem n1060_5_29j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨184297,409600,by decide,by decide⟩ : ℚ) (⟨124409,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_6_58j7 n1060_6_59j7
private theorem n1060_5_29j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨184297,409600,by decide,by decide⟩ : ℚ) (⟨124409,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_6_58j8 n1060_6_59j8
private theorem n1060_5_29j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨184297,409600,by decide,by decide⟩ : ℚ) (⟨124409,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_6_58j10 n1060_6_59j10
private theorem n1060_4_14j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨77743,172800,by decide,by decide⟩ : ℚ) (⟨124409,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_5_28j7 n1060_5_29j7
private theorem n1060_4_14j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨77743,172800,by decide,by decide⟩ : ℚ) (⟨124409,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_5_28j8 n1060_5_29j8
private theorem n1060_4_14j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨77743,172800,by decide,by decide⟩ : ℚ) (⟨124409,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_5_28j10 n1060_5_29j10
private theorem n1060_6_60j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨124409,276480,by decide,by decide⟩ : ℚ) (⟨1474513,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_6_60v (by simp) n1060_6_60t7
private theorem n1060_6_60j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨124409,276480,by decide,by decide⟩ : ℚ) (⟨1474513,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_6_60v (by simp) n1060_6_60t8
private theorem n1060_6_60j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨124409,276480,by decide,by decide⟩ : ℚ) (⟨1474513,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_6_60v (by simp) n1060_6_60t10
private theorem n1060_7_122j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨1474513,3276800,by decide,by decide⟩ : ℚ) (⟨63699577,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_7_122v (by simp) n1060_7_122t7
private theorem n1060_7_122j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨1474513,3276800,by decide,by decide⟩ : ℚ) (⟨63699577,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_7_122v (by simp) n1060_7_122t8
private theorem n1060_7_122j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨1474513,3276800,by decide,by decide⟩ : ℚ) (⟨63699577,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_7_122v (by simp) n1060_7_122t10
private theorem n1060_7_123j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨63699577,141557760,by decide,by decide⟩ : ℚ) (⟨4976569,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_7_123v (by simp) n1060_7_123t7
private theorem n1060_7_123j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨63699577,141557760,by decide,by decide⟩ : ℚ) (⟨4976569,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_7_123v (by simp) n1060_7_123t8
private theorem n1060_7_123j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨63699577,141557760,by decide,by decide⟩ : ℚ) (⟨4976569,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_7_123v (by simp) n1060_7_123t10
private theorem n1060_6_61j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨1474513,3276800,by decide,by decide⟩ : ℚ) (⟨4976569,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_7_122j7 n1060_7_123j7
private theorem n1060_6_61j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨1474513,3276800,by decide,by decide⟩ : ℚ) (⟨4976569,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_7_122j8 n1060_7_123j8
private theorem n1060_6_61j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨1474513,3276800,by decide,by decide⟩ : ℚ) (⟨4976569,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_7_122j10 n1060_7_123j10
private theorem n1060_5_30j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨124409,276480,by decide,by decide⟩ : ℚ) (⟨4976569,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_6_60j7 n1060_6_61j7
private theorem n1060_5_30j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨124409,276480,by decide,by decide⟩ : ℚ) (⟨4976569,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_6_60j8 n1060_6_61j8
private theorem n1060_5_30j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨124409,276480,by decide,by decide⟩ : ℚ) (⟨4976569,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_6_60j10 n1060_6_61j10
private theorem n1060_7_124j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4976569,11059200,by decide,by decide⟩ : ℚ) (⟨2359277,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_7_124v (by simp) n1060_7_124t7
private theorem n1060_7_124j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4976569,11059200,by decide,by decide⟩ : ℚ) (⟨2359277,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_7_124v (by simp) n1060_7_124t8
private theorem n1060_7_124j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4976569,11059200,by decide,by decide⟩ : ℚ) (⟨2359277,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_7_124v (by simp) n1060_7_124t10
private theorem n1060_7_125j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨2359277,5242880,by decide,by decide⟩ : ℚ) (⟨39812977,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_7_125v (by simp) n1060_7_125t8
private theorem n1060_8_250j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨2359277,5242880,by decide,by decide⟩ : ℚ) (⟨509605081,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_8_250v (by simp) n1060_8_250t7
private theorem n1060_8_250j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨2359277,5242880,by decide,by decide⟩ : ℚ) (⟨509605081,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_8_250v (by simp) n1060_8_250t10
private theorem n1060_8_251j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨509605081,1132462080,by decide,by decide⟩ : ℚ) (⟨39812977,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_8_251v (by simp) n1060_8_251t7
private theorem n1060_8_251j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨509605081,1132462080,by decide,by decide⟩ : ℚ) (⟨39812977,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_8_251v (by simp) n1060_8_251t10
private theorem n1060_7_125j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨2359277,5242880,by decide,by decide⟩ : ℚ) (⟨39812977,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_8_250j7 n1060_8_251j7
private theorem n1060_7_125j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨2359277,5242880,by decide,by decide⟩ : ℚ) (⟨39812977,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_8_250j10 n1060_8_251j10
private theorem n1060_6_62j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4976569,11059200,by decide,by decide⟩ : ℚ) (⟨39812977,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_7_124j7 n1060_7_125j7
private theorem n1060_6_62j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4976569,11059200,by decide,by decide⟩ : ℚ) (⟨39812977,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_7_124j8 n1060_7_125j8
private theorem n1060_6_62j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4976569,11059200,by decide,by decide⟩ : ℚ) (⟨39812977,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_7_124j10 n1060_7_125j10
private theorem n1060_7_126j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨39812977,88473600,by decide,by decide⟩ : ℚ) (⟨318504673,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_7_126v (by simp) n1060_7_126t8
private theorem n1060_8_252j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨39812977,88473600,by decide,by decide⟩ : ℚ) (⟨94371649,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_8_252v (by simp) n1060_8_252t7
private theorem n1060_8_252j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨39812977,88473600,by decide,by decide⟩ : ℚ) (⟨94371649,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_8_252v (by simp) n1060_8_252t10
private theorem n1060_8_253j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨94371649,209715200,by decide,by decide⟩ : ℚ) (⟨318504673,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_8_253v (by simp) n1060_8_253t10
private theorem n1060_9_506j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨94371649,209715200,by decide,by decide⟩ : ℚ) (⟨4076857753,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_9_506v (by simp) n1060_9_506t7
private theorem n1060_9_507j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4076857753,9059696640,by decide,by decide⟩ : ℚ) (⟨318504673,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_9_507v (by simp) n1060_9_507t7
private theorem n1060_8_253j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨94371649,209715200,by decide,by decide⟩ : ℚ) (⟨318504673,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_9_506j7 n1060_9_507j7
private theorem n1060_7_126j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨39812977,88473600,by decide,by decide⟩ : ℚ) (⟨318504673,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_8_252j7 n1060_8_253j7
private theorem n1060_7_126j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨39812977,88473600,by decide,by decide⟩ : ℚ) (⟨318504673,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_8_252j10 n1060_8_253j10
private theorem n1060_7_127j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨318504673,707788800,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_7_127v (by simp) n1060_7_127t8
private theorem n1060_9_508j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨318504673,707788800,by decide,by decide⟩ : ℚ) (⟨754974337,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_9_508v (by simp) n1060_9_508t7
private theorem n1060_9_508j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨318504673,707788800,by decide,by decide⟩ : ℚ) (⟨754974337,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_9_508v (by simp) n1060_9_508t10
private theorem n1060_9_509j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨754974337,1677721600,by decide,by decide⟩ : ℚ) (⟨509607821,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_9_509v (by simp) n1060_9_509t7
private theorem n1060_9_509j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨754974337,1677721600,by decide,by decide⟩ : ℚ) (⟨509607821,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_9_509v (by simp) n1060_9_509t10
private theorem n1060_8_254j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨318504673,707788800,by decide,by decide⟩ : ℚ) (⟨509607821,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_9_508j7 n1060_9_509j7
private theorem n1060_8_254j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨318504673,707788800,by decide,by decide⟩ : ℚ) (⟨509607821,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_9_508j10 n1060_9_509j10
private theorem n1060_8_255j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨509607821,1132462080,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_8_255v (by simp) n1060_8_255t7
private theorem n1060_8_255j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨509607821,1132462080,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1060_8_255v (by simp) n1060_8_255t10
private theorem n1060_7_127j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨318504673,707788800,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_8_254j7 n1060_8_255j7
private theorem n1060_7_127j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨318504673,707788800,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_8_254j10 n1060_8_255j10
private theorem n1060_6_63j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨39812977,88473600,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_7_126j7 n1060_7_127j7
private theorem n1060_6_63j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨39812977,88473600,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_7_126j8 n1060_7_127j8
private theorem n1060_6_63j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨39812977,88473600,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_7_126j10 n1060_7_127j10
private theorem n1060_5_31j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4976569,11059200,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_6_62j7 n1060_6_63j7
private theorem n1060_5_31j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4976569,11059200,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_6_62j8 n1060_6_63j8
private theorem n1060_5_31j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨4976569,11059200,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_6_62j10 n1060_6_63j10
private theorem n1060_4_15j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨124409,276480,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_5_30j7 n1060_5_31j7
private theorem n1060_4_15j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨124409,276480,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_5_30j8 n1060_5_31j8
private theorem n1060_4_15j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨124409,276480,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_5_30j10 n1060_5_31j10
private theorem n1060_3_7j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨77743,172800,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_4_14j7 n1060_4_15j7
private theorem n1060_3_7j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨77743,172800,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_4_14j8 n1060_4_15j8
private theorem n1060_3_7j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨77743,172800,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_4_14j10 n1060_4_15j10
private theorem n1060_2_3j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨607,1350,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_3_6j7 n1060_3_7j7
private theorem n1060_2_3j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨607,1350,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_3_6j8 n1060_3_7j8
private theorem n1060_2_3j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨607,1350,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_3_6j10 n1060_3_7j10
private theorem n1060_1_1j5 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨2423,5400,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1060_2_2j5 n1060_2_3j5
private theorem n1060_1_1j6 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨2423,5400,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1060_2_2j6 n1060_2_3j6
private theorem n1060_1_1j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨2423,5400,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_2_2j7 n1060_2_3j7
private theorem n1060_1_1j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨2423,5400,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_2_2j8 n1060_2_3j8
private theorem n1060_1_1j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨2423,5400,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_2_2j10 n1060_2_3j10
private theorem n1060_0_0j5 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1060_1_0j5 n1060_1_1j5
private theorem n1060_0_0j6 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1060_1_0j6 n1060_1_1j6
private theorem n1060_0_0j7 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1060_1_0j7 n1060_1_1j7
private theorem n1060_0_0j8 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1060_1_0j8 n1060_1_1j8
private theorem n1060_0_0j10 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1060_1_0j10 n1060_1_1j10
private theorem n1060_0_0j4 : SpanFeatureComponent (atomOwner ⟨1060,by decide⟩) 89 (⟨241,540,by decide,by decide⟩ : ℚ) (⟨9,20,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion96.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1060_valid endpointValue1061_valid endpointPass1060_4
theorem atomReplay1060 : Numerics.SpanFeatureBounds (atomOwner ⟨1060,by decide⟩) (atomSpan ⟨1060,by decide⟩) (atomLeft ⟨1060,by decide⟩) (atomRight ⟨1060,by decide⟩) := by
  have hs : atomSpan ⟨1060,by decide⟩ = 89 := by decide +kernel
  have hl : atomLeft ⟨1060,by decide⟩ = (⟨241,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1060,by decide⟩ = (⟨9,20,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1060_0_0j0
  · exact n1060_0_0j1
  · exact n1060_0_0j2
  · exact n1060_0_0j3
  · exact n1060_0_0j4
  · exact n1060_0_0j5
  · exact n1060_0_0j6
  · exact n1060_0_0j7
  · exact n1060_0_0j8
  · exact n1060_0_0j9
  · exact n1060_0_0j10
private theorem n1061_0_0j0 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_0_0v (by simp) n1061_0_0t0
private theorem n1061_0_0j1 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_0_0v (by simp) n1061_0_0t1
private theorem n1061_0_0j2 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_0_0v (by simp) n1061_0_0t2
private theorem n1061_0_0j3 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_0_0v (by simp) n1061_0_0t3
private theorem n1061_0_0j9 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_0_0v (by simp) n1061_0_0t9
private theorem n1061_3_0j5 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨77777,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_3_0v (by simp) n1061_3_0t5
private theorem n1061_3_0j6 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨77777,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes90) n1061_3_0v (fun _ => activeSpan90) n1061_3_0t6
private theorem n1061_6_0j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨39813263,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_6_0v (by simp) n1061_6_0t8
private theorem n1061_8_0j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨509608051,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_8_0v (by simp) n1061_8_0t7
private theorem n1061_9_0j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨20384318591,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_9_0v (by simp) n1061_9_0t10
private theorem n1061_9_1j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨20384318591,45298483200,by decide,by decide⟩ : ℚ) (⟨509608051,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_9_1v (by simp) n1061_9_1t10
private theorem n1061_8_0j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨509608051,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_9_0j10 n1061_9_1j10
private theorem n1061_9_2j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨509608051,1132462080,by decide,by decide⟩ : ℚ) (⟨754975103,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_9_2v (by simp) n1061_9_2t7
private theorem n1061_9_2j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨509608051,1132462080,by decide,by decide⟩ : ℚ) (⟨754975103,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_9_2v (by simp) n1061_9_2t10
private theorem n1061_9_3j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨754975103,1677721600,by decide,by decide⟩ : ℚ) (⟨318505247,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_9_3v (by simp) n1061_9_3t7
private theorem n1061_9_3j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨754975103,1677721600,by decide,by decide⟩ : ℚ) (⟨318505247,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_9_3v (by simp) n1061_9_3t10
private theorem n1061_8_1j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨509608051,1132462080,by decide,by decide⟩ : ℚ) (⟨318505247,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_9_2j7 n1061_9_3j7
private theorem n1061_8_1j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨509608051,1132462080,by decide,by decide⟩ : ℚ) (⟨318505247,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_9_2j10 n1061_9_3j10
private theorem n1061_7_0j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨318505247,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_8_0j7 n1061_8_1j7
private theorem n1061_7_0j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨318505247,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_8_0j10 n1061_8_1j10
private theorem n1061_9_4j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨318505247,707788800,by decide,by decide⟩ : ℚ) (⟨4076869223,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_9_4v (by simp) n1061_9_4t7
private theorem n1061_9_4j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨318505247,707788800,by decide,by decide⟩ : ℚ) (⟨4076869223,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_9_4v (by simp) n1061_9_4t10
private theorem n1061_9_5j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨4076869223,9059696640,by decide,by decide⟩ : ℚ) (⟨94372031,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_9_5v (by simp) n1061_9_5t7
private theorem n1061_9_5j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨4076869223,9059696640,by decide,by decide⟩ : ℚ) (⟨94372031,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_9_5v (by simp) n1061_9_5t10
private theorem n1061_8_2j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨318505247,707788800,by decide,by decide⟩ : ℚ) (⟨94372031,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_9_4j7 n1061_9_5j7
private theorem n1061_8_2j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨318505247,707788800,by decide,by decide⟩ : ℚ) (⟨94372031,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_9_4j10 n1061_9_5j10
private theorem n1061_8_3j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨94372031,209715200,by decide,by decide⟩ : ℚ) (⟨39813263,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_8_3v (by simp) n1061_8_3t7
private theorem n1061_8_3j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨94372031,209715200,by decide,by decide⟩ : ℚ) (⟨39813263,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_8_3v (by simp) n1061_8_3t10
private theorem n1061_7_1j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨318505247,707788800,by decide,by decide⟩ : ℚ) (⟨39813263,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_8_2j7 n1061_8_3j7
private theorem n1061_7_1j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨318505247,707788800,by decide,by decide⟩ : ℚ) (⟨39813263,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_8_2j10 n1061_8_3j10
private theorem n1061_6_0j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨39813263,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_7_0j7 n1061_7_1j7
private theorem n1061_6_0j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨39813263,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_7_0j10 n1061_7_1j10
private theorem n1061_7_2j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨39813263,88473600,by decide,by decide⟩ : ℚ) (⟨471863,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_7_2v (by simp) n1061_7_2t8
private theorem n1061_8_4j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨39813263,88473600,by decide,by decide⟩ : ℚ) (⟨509610791,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_8_4v (by simp) n1061_8_4t7
private theorem n1061_8_4j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨39813263,88473600,by decide,by decide⟩ : ℚ) (⟨509610791,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_8_4v (by simp) n1061_8_4t10
private theorem n1061_8_5j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨509610791,1132462080,by decide,by decide⟩ : ℚ) (⟨471863,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_8_5v (by simp) n1061_8_5t7
private theorem n1061_8_5j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨509610791,1132462080,by decide,by decide⟩ : ℚ) (⟨471863,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_8_5v (by simp) n1061_8_5t10
private theorem n1061_7_2j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨39813263,88473600,by decide,by decide⟩ : ℚ) (⟨471863,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_8_4j7 n1061_8_5j7
private theorem n1061_7_2j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨39813263,88473600,by decide,by decide⟩ : ℚ) (⟨471863,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_8_4j10 n1061_8_5j10
private theorem n1061_7_3j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨471863,1048576,by decide,by decide⟩ : ℚ) (⟨4976711,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_7_3v (by simp) n1061_7_3t7
private theorem n1061_7_3j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨471863,1048576,by decide,by decide⟩ : ℚ) (⟨4976711,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_7_3v (by simp) n1061_7_3t8
private theorem n1061_7_3j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨471863,1048576,by decide,by decide⟩ : ℚ) (⟨4976711,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_7_3v (by simp) n1061_7_3t10
private theorem n1061_6_1j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨39813263,88473600,by decide,by decide⟩ : ℚ) (⟨4976711,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_7_2j7 n1061_7_3j7
private theorem n1061_6_1j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨39813263,88473600,by decide,by decide⟩ : ℚ) (⟨4976711,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_7_2j8 n1061_7_3j8
private theorem n1061_6_1j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨39813263,88473600,by decide,by decide⟩ : ℚ) (⟨4976711,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_7_2j10 n1061_7_3j10
private theorem n1061_5_0j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨4976711,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_6_0j7 n1061_6_1j7
private theorem n1061_5_0j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨4976711,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_6_0j8 n1061_6_1j8
private theorem n1061_5_0j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨4976711,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_6_0j10 n1061_6_1j10
private theorem n1061_7_4j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨4976711,11059200,by decide,by decide⟩ : ℚ) (⟨63702407,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_7_4v (by simp) n1061_7_4t7
private theorem n1061_7_4j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨4976711,11059200,by decide,by decide⟩ : ℚ) (⟨63702407,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_7_4v (by simp) n1061_7_4t8
private theorem n1061_7_4j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨4976711,11059200,by decide,by decide⟩ : ℚ) (⟨63702407,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_7_4v (by simp) n1061_7_4t10
private theorem n1061_7_5j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨63702407,141557760,by decide,by decide⟩ : ℚ) (⟨1474607,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_7_5v (by simp) n1061_7_5t7
private theorem n1061_7_5j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨63702407,141557760,by decide,by decide⟩ : ℚ) (⟨1474607,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_7_5v (by simp) n1061_7_5t8
private theorem n1061_7_5j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨63702407,141557760,by decide,by decide⟩ : ℚ) (⟨1474607,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_7_5v (by simp) n1061_7_5t10
private theorem n1061_6_2j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨4976711,11059200,by decide,by decide⟩ : ℚ) (⟨1474607,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_7_4j7 n1061_7_5j7
private theorem n1061_6_2j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨4976711,11059200,by decide,by decide⟩ : ℚ) (⟨1474607,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_7_4j8 n1061_7_5j8
private theorem n1061_6_2j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨4976711,11059200,by decide,by decide⟩ : ℚ) (⟨1474607,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_7_4j10 n1061_7_5j10
private theorem n1061_6_3j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨1474607,3276800,by decide,by decide⟩ : ℚ) (⟨124423,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_6_3v (by simp) n1061_6_3t7
private theorem n1061_6_3j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨1474607,3276800,by decide,by decide⟩ : ℚ) (⟨124423,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_6_3v (by simp) n1061_6_3t8
private theorem n1061_6_3j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨1474607,3276800,by decide,by decide⟩ : ℚ) (⟨124423,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_6_3v (by simp) n1061_6_3t10
private theorem n1061_5_1j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨4976711,11059200,by decide,by decide⟩ : ℚ) (⟨124423,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_6_2j7 n1061_6_3j7
private theorem n1061_5_1j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨4976711,11059200,by decide,by decide⟩ : ℚ) (⟨124423,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_6_2j8 n1061_6_3j8
private theorem n1061_5_1j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨4976711,11059200,by decide,by decide⟩ : ℚ) (⟨124423,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_6_2j10 n1061_6_3j10
private theorem n1061_4_0j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨124423,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_5_0j7 n1061_5_1j7
private theorem n1061_4_0j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨124423,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_5_0j8 n1061_5_1j8
private theorem n1061_4_0j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨124423,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_5_0j10 n1061_5_1j10
private theorem n1061_6_4j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨124423,276480,by decide,by decide⟩ : ℚ) (⟨7963319,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_6_4v (by simp) n1061_6_4t7
private theorem n1061_6_4j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨124423,276480,by decide,by decide⟩ : ℚ) (⟨7963319,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_6_4v (by simp) n1061_6_4t8
private theorem n1061_6_4j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨124423,276480,by decide,by decide⟩ : ℚ) (⟨7963319,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_6_4v (by simp) n1061_6_4t10
private theorem n1061_6_5j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨7963319,17694720,by decide,by decide⟩ : ℚ) (⟨184343,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_6_5v (by simp) n1061_6_5t7
private theorem n1061_6_5j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨7963319,17694720,by decide,by decide⟩ : ℚ) (⟨184343,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_6_5v (by simp) n1061_6_5t8
private theorem n1061_6_5j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨7963319,17694720,by decide,by decide⟩ : ℚ) (⟨184343,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_6_5v (by simp) n1061_6_5t10
private theorem n1061_5_2j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨124423,276480,by decide,by decide⟩ : ℚ) (⟨184343,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_6_4j7 n1061_6_5j7
private theorem n1061_5_2j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨124423,276480,by decide,by decide⟩ : ℚ) (⟨184343,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_6_4j8 n1061_6_5j8
private theorem n1061_5_2j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨124423,276480,by decide,by decide⟩ : ℚ) (⟨184343,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_6_4j10 n1061_6_5j10
private theorem n1061_5_3j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨184343,409600,by decide,by decide⟩ : ℚ) (⟨77777,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_5_3v (by simp) n1061_5_3t7
private theorem n1061_5_3j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨184343,409600,by decide,by decide⟩ : ℚ) (⟨77777,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_5_3v (by simp) n1061_5_3t8
private theorem n1061_5_3j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨184343,409600,by decide,by decide⟩ : ℚ) (⟨77777,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_5_3v (by simp) n1061_5_3t10
private theorem n1061_4_1j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨124423,276480,by decide,by decide⟩ : ℚ) (⟨77777,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_5_2j7 n1061_5_3j7
private theorem n1061_4_1j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨124423,276480,by decide,by decide⟩ : ℚ) (⟨77777,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_5_2j8 n1061_5_3j8
private theorem n1061_4_1j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨124423,276480,by decide,by decide⟩ : ℚ) (⟨77777,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_5_2j10 n1061_5_3j10
private theorem n1061_3_0j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨77777,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_4_0j7 n1061_4_1j7
private theorem n1061_3_0j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨77777,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_4_0j8 n1061_4_1j8
private theorem n1061_3_0j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨77777,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_4_0j10 n1061_4_1j10
private theorem n1061_3_1j5 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨77777,172800,by decide,by decide⟩ : ℚ) (⟨304,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_3_1v (by simp) n1061_3_1t5
private theorem n1061_3_1j6 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨77777,172800,by decide,by decide⟩ : ℚ) (⟨304,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes90) n1061_3_1v (fun _ => activeSpan90) n1061_3_1t6
private theorem n1061_5_4j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨77777,172800,by decide,by decide⟩ : ℚ) (⟨995663,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_5_4v (by simp) n1061_5_4t7
private theorem n1061_5_4j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨77777,172800,by decide,by decide⟩ : ℚ) (⟨995663,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_5_4v (by simp) n1061_5_4t8
private theorem n1061_5_4j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨77777,172800,by decide,by decide⟩ : ℚ) (⟨995663,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_5_4v (by simp) n1061_5_4t10
private theorem n1061_5_5j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨995663,2211840,by decide,by decide⟩ : ℚ) (⟨23051,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_5_5v (by simp) n1061_5_5t7
private theorem n1061_5_5j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨995663,2211840,by decide,by decide⟩ : ℚ) (⟨23051,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_5_5v (by simp) n1061_5_5t8
private theorem n1061_5_5j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨995663,2211840,by decide,by decide⟩ : ℚ) (⟨23051,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_5_5v (by simp) n1061_5_5t10
private theorem n1061_4_2j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨77777,172800,by decide,by decide⟩ : ℚ) (⟨23051,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_5_4j7 n1061_5_5j7
private theorem n1061_4_2j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨77777,172800,by decide,by decide⟩ : ℚ) (⟨23051,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_5_4j8 n1061_5_5j8
private theorem n1061_4_2j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨77777,172800,by decide,by decide⟩ : ℚ) (⟨23051,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_5_4j10 n1061_5_5j10
private theorem n1061_4_3j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨23051,51200,by decide,by decide⟩ : ℚ) (⟨304,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_4_3v (by simp) n1061_4_3t7
private theorem n1061_4_3j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨23051,51200,by decide,by decide⟩ : ℚ) (⟨304,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_4_3v (by simp) n1061_4_3t8
private theorem n1061_4_3j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨23051,51200,by decide,by decide⟩ : ℚ) (⟨304,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_4_3v (by simp) n1061_4_3t10
private theorem n1061_3_1j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨77777,172800,by decide,by decide⟩ : ℚ) (⟨304,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_4_2j7 n1061_4_3j7
private theorem n1061_3_1j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨77777,172800,by decide,by decide⟩ : ℚ) (⟨304,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_4_2j8 n1061_4_3j8
private theorem n1061_3_1j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨77777,172800,by decide,by decide⟩ : ℚ) (⟨304,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_4_2j10 n1061_4_3j10
private theorem n1061_2_0j5 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨304,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1061_3_0j5 n1061_3_1j5
private theorem n1061_2_0j6 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨304,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1061_3_0j6 n1061_3_1j6
private theorem n1061_2_0j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨304,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_3_0j7 n1061_3_1j7
private theorem n1061_2_0j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨304,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_3_0j8 n1061_3_1j8
private theorem n1061_2_0j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨304,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_3_0j10 n1061_3_1j10
private theorem n1061_2_1j5 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨304,675,by decide,by decide⟩ : ℚ) (⟨2437,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_2_1v (by simp) n1061_2_1t5
private theorem n1061_2_1j6 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨304,675,by decide,by decide⟩ : ℚ) (⟨2437,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes90) n1061_2_1v (fun _ => activeSpan90) n1061_2_1t6
private theorem n1061_4_4j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨304,675,by decide,by decide⟩ : ℚ) (⟨124571,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_4_4v (by simp) n1061_4_4t7
private theorem n1061_4_4j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨304,675,by decide,by decide⟩ : ℚ) (⟨124571,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_4_4v (by simp) n1061_4_4t8
private theorem n1061_4_4j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨304,675,by decide,by decide⟩ : ℚ) (⟨124571,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_4_4v (by simp) n1061_4_4t10
private theorem n1061_4_5j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨124571,276480,by decide,by decide⟩ : ℚ) (⟨577,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_4_5v (by simp) n1061_4_5t7
private theorem n1061_4_5j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨124571,276480,by decide,by decide⟩ : ℚ) (⟨577,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_4_5v (by simp) n1061_4_5t8
private theorem n1061_4_5j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨124571,276480,by decide,by decide⟩ : ℚ) (⟨577,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_4_5v (by simp) n1061_4_5t10
private theorem n1061_3_2j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨304,675,by decide,by decide⟩ : ℚ) (⟨577,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_4_4j7 n1061_4_5j7
private theorem n1061_3_2j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨304,675,by decide,by decide⟩ : ℚ) (⟨577,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_4_4j8 n1061_4_5j8
private theorem n1061_3_2j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨304,675,by decide,by decide⟩ : ℚ) (⟨577,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_4_4j10 n1061_4_5j10
private theorem n1061_3_3j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨577,1280,by decide,by decide⟩ : ℚ) (⟨2437,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_3_3v (by simp) n1061_3_3t7
private theorem n1061_3_3j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨577,1280,by decide,by decide⟩ : ℚ) (⟨2437,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_3_3v (by simp) n1061_3_3t8
private theorem n1061_3_3j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨577,1280,by decide,by decide⟩ : ℚ) (⟨2437,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_3_3v (by simp) n1061_3_3t10
private theorem n1061_2_1j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨304,675,by decide,by decide⟩ : ℚ) (⟨2437,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_3_2j7 n1061_3_3j7
private theorem n1061_2_1j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨304,675,by decide,by decide⟩ : ℚ) (⟨2437,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_3_2j8 n1061_3_3j8
private theorem n1061_2_1j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨304,675,by decide,by decide⟩ : ℚ) (⟨2437,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_3_2j10 n1061_3_3j10
private theorem n1061_1_0j5 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨2437,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1061_2_0j5 n1061_2_1j5
private theorem n1061_1_0j6 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨2437,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1061_2_0j6 n1061_2_1j6
private theorem n1061_1_0j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨2437,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_2_0j7 n1061_2_1j7
private theorem n1061_1_0j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨2437,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_2_0j8 n1061_2_1j8
private theorem n1061_1_0j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨2437,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_2_0j10 n1061_2_1j10
private theorem n1061_1_1j5 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨2437,5400,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_1_1v (by simp) n1061_1_1t5
private theorem n1061_2_2j6 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨2437,5400,by decide,by decide⟩ : ℚ) (⟨181,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes90) n1061_2_2v (fun _ => activeSpan90) n1061_2_2t6
private theorem n1061_2_2j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨2437,5400,by decide,by decide⟩ : ℚ) (⟨181,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_2_2v (by simp) n1061_2_2t10
private theorem n1061_3_4j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨2437,5400,by decide,by decide⟩ : ℚ) (⟨15617,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_3_4v (by simp) n1061_3_4t7
private theorem n1061_3_4j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨2437,5400,by decide,by decide⟩ : ℚ) (⟨15617,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_3_4v (by simp) n1061_3_4t8
private theorem n1061_3_5j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨15617,34560,by decide,by decide⟩ : ℚ) (⟨181,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_3_5v (by simp) n1061_3_5t7
private theorem n1061_3_5j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨15617,34560,by decide,by decide⟩ : ℚ) (⟨181,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_3_5v (by simp) n1061_3_5t8
private theorem n1061_2_2j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨2437,5400,by decide,by decide⟩ : ℚ) (⟨181,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_3_4j7 n1061_3_5j7
private theorem n1061_2_2j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨2437,5400,by decide,by decide⟩ : ℚ) (⟨181,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_3_4j8 n1061_3_5j8
private theorem n1061_2_3j6 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨181,400,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes90) n1061_2_3v (fun _ => activeSpan90) n1061_2_3t6
private theorem n1061_3_6j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨181,400,by decide,by decide⟩ : ℚ) (⟨78299,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_3_6v (by simp) n1061_3_6t10
private theorem n1061_4_12j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨181,400,by decide,by decide⟩ : ℚ) (⟨625967,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_4_12v (by simp) n1061_4_12t7
private theorem n1061_4_12j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨181,400,by decide,by decide⟩ : ℚ) (⟨625967,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_4_12v (by simp) n1061_4_12t8
private theorem n1061_4_13j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨625967,1382400,by decide,by decide⟩ : ℚ) (⟨78299,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_4_13v (by simp) n1061_4_13t7
private theorem n1061_4_13j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨625967,1382400,by decide,by decide⟩ : ℚ) (⟨78299,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_4_13v (by simp) n1061_4_13t8
private theorem n1061_3_6j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨181,400,by decide,by decide⟩ : ℚ) (⟨78299,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_4_12j7 n1061_4_13j7
private theorem n1061_3_6j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨181,400,by decide,by decide⟩ : ℚ) (⟨78299,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_4_12j8 n1061_4_13j8
private theorem n1061_4_14j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨78299,172800,by decide,by decide⟩ : ℚ) (⟨4643,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_4_14v (by simp) n1061_4_14t10
private theorem n1061_5_28j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨78299,172800,by decide,by decide⟩ : ℚ) (⟨5012803,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_5_28v (by simp) n1061_5_28t7
private theorem n1061_5_28j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨78299,172800,by decide,by decide⟩ : ℚ) (⟨5012803,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_5_28v (by simp) n1061_5_28t8
private theorem n1061_5_29j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨5012803,11059200,by decide,by decide⟩ : ℚ) (⟨4643,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_5_29v (by simp) n1061_5_29t7
private theorem n1061_5_29j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨5012803,11059200,by decide,by decide⟩ : ℚ) (⟨4643,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_5_29v (by simp) n1061_5_29t8
private theorem n1061_4_14j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨78299,172800,by decide,by decide⟩ : ℚ) (⟨4643,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_5_28j7 n1061_5_29j7
private theorem n1061_4_14j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨78299,172800,by decide,by decide⟩ : ℚ) (⟨4643,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_5_28j8 n1061_5_29j8
private theorem n1061_5_30j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨4643,10240,by decide,by decide⟩ : ℚ) (⟨5016041,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_5_30v (by simp) n1061_5_30t10
private theorem n1061_6_60j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨4643,10240,by decide,by decide⟩ : ℚ) (⟨40121963,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_6_60v (by simp) n1061_6_60t7
private theorem n1061_6_60j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨4643,10240,by decide,by decide⟩ : ℚ) (⟨40121963,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_6_60v (by simp) n1061_6_60t8
private theorem n1061_6_61j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨40121963,88473600,by decide,by decide⟩ : ℚ) (⟨5016041,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_6_61v (by simp) n1061_6_61t7
private theorem n1061_6_61j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨40121963,88473600,by decide,by decide⟩ : ℚ) (⟨5016041,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_6_61v (by simp) n1061_6_61t8
private theorem n1061_5_30j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨4643,10240,by decide,by decide⟩ : ℚ) (⟨5016041,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_6_60j7 n1061_6_61j7
private theorem n1061_5_30j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨4643,10240,by decide,by decide⟩ : ℚ) (⟨5016041,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_6_60j8 n1061_6_61j8
private theorem n1061_6_62j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨5016041,11059200,by decide,by decide⟩ : ℚ) (⟨1486467,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_6_62v (by simp) n1061_6_62t8
private theorem n1061_6_62j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨5016041,11059200,by decide,by decide⟩ : ℚ) (⟨1486467,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_6_62v (by simp) n1061_6_62t10
private theorem n1061_7_124j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨5016041,11059200,by decide,by decide⟩ : ℚ) (⟨64210367,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_7_124v (by simp) n1061_7_124t7
private theorem n1061_7_125j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨64210367,141557760,by decide,by decide⟩ : ℚ) (⟨1486467,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_7_125v (by simp) n1061_7_125t7
private theorem n1061_6_62j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨5016041,11059200,by decide,by decide⟩ : ℚ) (⟨1486467,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_7_124j7 n1061_7_125j7
private theorem n1061_7_126j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨1486467,3276800,by decide,by decide⟩ : ℚ) (⟨321101729,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_7_126v (by simp) n1061_7_126t7
private theorem n1061_7_126j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨1486467,3276800,by decide,by decide⟩ : ℚ) (⟨321101729,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_7_126v (by simp) n1061_7_126t8
private theorem n1061_7_126j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨1486467,3276800,by decide,by decide⟩ : ℚ) (⟨321101729,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_7_126v (by simp) n1061_7_126t10
private theorem n1061_8_254j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨321101729,707788800,by decide,by decide⟩ : ℚ) (⟨19028983,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_8_254v (by simp) n1061_8_254t7
private theorem n1061_8_254j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨321101729,707788800,by decide,by decide⟩ : ℚ) (⟨19028983,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_8_254v (by simp) n1061_8_254t8
private theorem n1061_8_254j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨321101729,707788800,by decide,by decide⟩ : ℚ) (⟨19028983,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_8_254v (by simp) n1061_8_254t10
private theorem n1061_9_510j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨19028983,41943040,by decide,by decide⟩ : ℚ) (⟨20551696001,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_9_510v (by simp) n1061_9_510t7
private theorem n1061_9_510j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨19028983,41943040,by decide,by decide⟩ : ℚ) (⟨20551696001,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_9_510v (by simp) n1061_9_510t8
private theorem n1061_9_510j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨19028983,41943040,by decide,by decide⟩ : ℚ) (⟨20551696001,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_9_510v (by simp) n1061_9_510t10
private theorem n1061_9_511j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨20551696001,45298483200,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_9_511v (by simp) n1061_9_511t7
private theorem n1061_9_511j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨20551696001,45298483200,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_9_511v (by simp) n1061_9_511t8
private theorem n1061_9_511j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨20551696001,45298483200,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1061_9_511v (by simp) n1061_9_511t10
private theorem n1061_8_255j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨19028983,41943040,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_9_510j7 n1061_9_511j7
private theorem n1061_8_255j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨19028983,41943040,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_9_510j8 n1061_9_511j8
private theorem n1061_8_255j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨19028983,41943040,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_9_510j10 n1061_9_511j10
private theorem n1061_7_127j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨321101729,707788800,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_8_254j7 n1061_8_255j7
private theorem n1061_7_127j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨321101729,707788800,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_8_254j8 n1061_8_255j8
private theorem n1061_7_127j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨321101729,707788800,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_8_254j10 n1061_8_255j10
private theorem n1061_6_63j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨1486467,3276800,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_7_126j7 n1061_7_127j7
private theorem n1061_6_63j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨1486467,3276800,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_7_126j8 n1061_7_127j8
private theorem n1061_6_63j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨1486467,3276800,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_7_126j10 n1061_7_127j10
private theorem n1061_5_31j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨5016041,11059200,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_6_62j7 n1061_6_63j7
private theorem n1061_5_31j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨5016041,11059200,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_6_62j8 n1061_6_63j8
private theorem n1061_5_31j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨5016041,11059200,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_6_62j10 n1061_6_63j10
private theorem n1061_4_15j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨4643,10240,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_5_30j7 n1061_5_31j7
private theorem n1061_4_15j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨4643,10240,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_5_30j8 n1061_5_31j8
private theorem n1061_4_15j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨4643,10240,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_5_30j10 n1061_5_31j10
private theorem n1061_3_7j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨78299,172800,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_4_14j7 n1061_4_15j7
private theorem n1061_3_7j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨78299,172800,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_4_14j8 n1061_4_15j8
private theorem n1061_3_7j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨78299,172800,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_4_14j10 n1061_4_15j10
private theorem n1061_2_3j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨181,400,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_3_6j7 n1061_3_7j7
private theorem n1061_2_3j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨181,400,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_3_6j8 n1061_3_7j8
private theorem n1061_2_3j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨181,400,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_3_6j10 n1061_3_7j10
private theorem n1061_1_1j6 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨2437,5400,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1061_2_2j6 n1061_2_3j6
private theorem n1061_1_1j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨2437,5400,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_2_2j7 n1061_2_3j7
private theorem n1061_1_1j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨2437,5400,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_2_2j8 n1061_2_3j8
private theorem n1061_1_1j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨2437,5400,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_2_2j10 n1061_2_3j10
private theorem n1061_0_0j5 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1061_1_0j5 n1061_1_1j5
private theorem n1061_0_0j6 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1061_1_0j6 n1061_1_1j6
private theorem n1061_0_0j7 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1061_1_0j7 n1061_1_1j7
private theorem n1061_0_0j8 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1061_1_0j8 n1061_1_1j8
private theorem n1061_0_0j10 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1061_1_0j10 n1061_1_1j10
private theorem n1061_0_0j4 : SpanFeatureComponent (atomOwner ⟨1061,by decide⟩) 90 (⟨9,20,by decide,by decide⟩ : ℚ) (⟨49,108,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion97.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1061_valid endpointValue1062_valid endpointPass1061_4
theorem atomReplay1061 : Numerics.SpanFeatureBounds (atomOwner ⟨1061,by decide⟩) (atomSpan ⟨1061,by decide⟩) (atomLeft ⟨1061,by decide⟩) (atomRight ⟨1061,by decide⟩) := by
  have hs : atomSpan ⟨1061,by decide⟩ = 90 := by decide +kernel
  have hl : atomLeft ⟨1061,by decide⟩ = (⟨9,20,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1061,by decide⟩ = (⟨49,108,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1061_0_0j0
  · exact n1061_0_0j1
  · exact n1061_0_0j2
  · exact n1061_0_0j3
  · exact n1061_0_0j4
  · exact n1061_0_0j5
  · exact n1061_0_0j6
  · exact n1061_0_0j7
  · exact n1061_0_0j8
  · exact n1061_0_0j9
  · exact n1061_0_0j10
private theorem n1062_0_0j0 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨91,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_0_0v (by simp) n1062_0_0t0
private theorem n1062_0_0j1 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨91,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_0_0v (by simp) n1062_0_0t1
private theorem n1062_0_0j2 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨91,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_0_0v (by simp) n1062_0_0t2
private theorem n1062_0_0j3 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨91,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_0_0v (by simp) n1062_0_0t3
private theorem n1062_0_0j9 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨91,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_0_0v (by simp) n1062_0_0t9
private theorem n1062_1_0j6 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨491,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes90) n1062_1_0v (fun _ => activeSpan90) n1062_1_0t6
private theorem n1062_2_0j5 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨2907,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_2_0v (by simp) n1062_2_0t5
private theorem n1062_8_0j7 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨761203053,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_8_0v (by simp) n1062_8_0t7
private theorem n1062_8_0j8 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨761203053,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_8_0v (by simp) n1062_8_0t8
private theorem n1062_8_0j10 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨761203053,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_8_0v (by simp) n1062_8_0t10
private theorem n1062_8_1j7 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨761203053,1677721600,by decide,by decide⟩ : ℚ) (⟨2569109311,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_8_1v (by simp) n1062_8_1t7
private theorem n1062_8_1j8 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨761203053,1677721600,by decide,by decide⟩ : ℚ) (⟨2569109311,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_8_1v (by simp) n1062_8_1t8
private theorem n1062_8_1j10 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨761203053,1677721600,by decide,by decide⟩ : ℚ) (⟨2569109311,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_8_1v (by simp) n1062_8_1t10
private theorem n1062_7_0j7 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨2569109311,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1062_8_0j7 n1062_8_1j7
private theorem n1062_7_0j8 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨2569109311,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1062_8_0j8 n1062_8_1j8
private theorem n1062_7_0j10 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨2569109311,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1062_8_0j10 n1062_8_1j10
private theorem n1062_7_1j7 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨2569109311,5662310400,by decide,by decide⟩ : ℚ) (⟨11894477,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_7_1v (by simp) n1062_7_1t7
private theorem n1062_7_1j8 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨2569109311,5662310400,by decide,by decide⟩ : ℚ) (⟨11894477,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_7_1v (by simp) n1062_7_1t8
private theorem n1062_7_1j10 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨2569109311,5662310400,by decide,by decide⟩ : ℚ) (⟨11894477,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_7_1v (by simp) n1062_7_1t10
private theorem n1062_6_0j7 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨11894477,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1062_7_0j7 n1062_7_1j7
private theorem n1062_6_0j8 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨11894477,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1062_7_0j8 n1062_7_1j8
private theorem n1062_6_0j10 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨11894477,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1062_7_0j10 n1062_7_1j10
private theorem n1062_6_1j7 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨11894477,26214400,by decide,by decide⟩ : ℚ) (⟨8029379,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_6_1v (by simp) n1062_6_1t7
private theorem n1062_6_1j8 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨11894477,26214400,by decide,by decide⟩ : ℚ) (⟨8029379,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_6_1v (by simp) n1062_6_1t8
private theorem n1062_6_1j10 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨11894477,26214400,by decide,by decide⟩ : ℚ) (⟨8029379,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_6_1v (by simp) n1062_6_1t10
private theorem n1062_5_0j7 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨8029379,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1062_6_0j7 n1062_6_1j7
private theorem n1062_5_0j8 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨8029379,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1062_6_0j8 n1062_6_1j8
private theorem n1062_5_0j10 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨8029379,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1062_6_0j10 n1062_6_1j10
private theorem n1062_5_1j7 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨8029379,17694720,by decide,by decide⟩ : ℚ) (⟨185893,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_5_1v (by simp) n1062_5_1t7
private theorem n1062_5_1j8 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨8029379,17694720,by decide,by decide⟩ : ℚ) (⟨185893,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_5_1v (by simp) n1062_5_1t8
private theorem n1062_5_1j10 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨8029379,17694720,by decide,by decide⟩ : ℚ) (⟨185893,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_5_1v (by simp) n1062_5_1t10
private theorem n1062_4_0j7 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨185893,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1062_5_0j7 n1062_5_1j7
private theorem n1062_4_0j8 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨185893,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1062_5_0j8 n1062_5_1j8
private theorem n1062_4_0j10 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨185893,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1062_5_0j10 n1062_5_1j10
private theorem n1062_4_1j10 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨185893,409600,by decide,by decide⟩ : ℚ) (⟨627571,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_4_1v (by simp) n1062_4_1t10
private theorem n1062_5_2j7 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨185893,409600,by decide,by decide⟩ : ℚ) (⟨40158773,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_5_2v (by simp) n1062_5_2t7
private theorem n1062_5_2j8 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨185893,409600,by decide,by decide⟩ : ℚ) (⟨40158773,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_5_2v (by simp) n1062_5_2t8
private theorem n1062_5_3j7 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨40158773,88473600,by decide,by decide⟩ : ℚ) (⟨627571,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_5_3v (by simp) n1062_5_3t7
private theorem n1062_5_3j8 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨40158773,88473600,by decide,by decide⟩ : ℚ) (⟨627571,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_5_3v (by simp) n1062_5_3t8
private theorem n1062_4_1j7 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨185893,409600,by decide,by decide⟩ : ℚ) (⟨627571,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1062_5_2j7 n1062_5_3j7
private theorem n1062_4_1j8 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨185893,409600,by decide,by decide⟩ : ℚ) (⟨627571,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1062_5_2j8 n1062_5_3j8
private theorem n1062_3_0j7 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨627571,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1062_4_0j7 n1062_4_1j7
private theorem n1062_3_0j8 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨627571,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1062_4_0j8 n1062_4_1j8
private theorem n1062_3_0j10 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨627571,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1062_4_0j10 n1062_4_1j10
private theorem n1062_3_1j8 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨627571,1382400,by decide,by decide⟩ : ℚ) (⟨2907,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_3_1v (by simp) n1062_3_1t8
private theorem n1062_3_1j10 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨627571,1382400,by decide,by decide⟩ : ℚ) (⟨2907,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_3_1v (by simp) n1062_3_1t10
private theorem n1062_4_2j7 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨627571,1382400,by decide,by decide⟩ : ℚ) (⟨1004393,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_4_2v (by simp) n1062_4_2t7
private theorem n1062_4_3j7 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨1004393,2211840,by decide,by decide⟩ : ℚ) (⟨2907,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_4_3v (by simp) n1062_4_3t7
private theorem n1062_3_1j7 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨627571,1382400,by decide,by decide⟩ : ℚ) (⟨2907,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1062_4_2j7 n1062_4_3j7
private theorem n1062_2_0j7 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨2907,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1062_3_0j7 n1062_3_1j7
private theorem n1062_2_0j8 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨2907,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1062_3_0j8 n1062_3_1j8
private theorem n1062_2_0j10 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨2907,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1062_3_0j10 n1062_3_1j10
private theorem n1062_2_1j5 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨2907,6400,by decide,by decide⟩ : ℚ) (⟨491,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_2_1v (by simp) n1062_2_1t5
private theorem n1062_2_1j7 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨2907,6400,by decide,by decide⟩ : ℚ) (⟨491,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_2_1v (by simp) n1062_2_1t7
private theorem n1062_2_1j8 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨2907,6400,by decide,by decide⟩ : ℚ) (⟨491,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_2_1v (by simp) n1062_2_1t8
private theorem n1062_2_1j10 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨2907,6400,by decide,by decide⟩ : ℚ) (⟨491,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_2_1v (by simp) n1062_2_1t10
private theorem n1062_1_0j5 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨491,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1062_2_0j5 n1062_2_1j5
private theorem n1062_1_0j7 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨491,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1062_2_0j7 n1062_2_1j7
private theorem n1062_1_0j8 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨491,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1062_2_0j8 n1062_2_1j8
private theorem n1062_1_0j10 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨491,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1062_2_0j10 n1062_2_1j10
private theorem n1062_1_1j5 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨491,1080,by decide,by decide⟩ : ℚ) (⟨91,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_1_1v (by simp) n1062_1_1t5
private theorem n1062_1_1j6 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨491,1080,by decide,by decide⟩ : ℚ) (⟨91,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes90) n1062_1_1v (fun _ => activeSpan90) n1062_1_1t6
private theorem n1062_1_1j7 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨491,1080,by decide,by decide⟩ : ℚ) (⟨91,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_1_1v (by simp) n1062_1_1t7
private theorem n1062_1_1j8 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨491,1080,by decide,by decide⟩ : ℚ) (⟨91,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_1_1v (by simp) n1062_1_1t8
private theorem n1062_1_1j10 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨491,1080,by decide,by decide⟩ : ℚ) (⟨91,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1062_1_1v (by simp) n1062_1_1t10
private theorem n1062_0_0j5 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨91,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1062_1_0j5 n1062_1_1j5
private theorem n1062_0_0j6 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨91,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1062_1_0j6 n1062_1_1j6
private theorem n1062_0_0j7 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨91,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1062_1_0j7 n1062_1_1j7
private theorem n1062_0_0j8 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨91,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1062_1_0j8 n1062_1_1j8
private theorem n1062_0_0j10 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨91,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1062_1_0j10 n1062_1_1j10
private theorem n1062_0_0j4 : SpanFeatureComponent (atomOwner ⟨1062,by decide⟩) 90 (⟨49,108,by decide,by decide⟩ : ℚ) (⟨91,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion97.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1062_valid endpointValue1063_valid endpointPass1062_4
theorem atomReplay1062 : Numerics.SpanFeatureBounds (atomOwner ⟨1062,by decide⟩) (atomSpan ⟨1062,by decide⟩) (atomLeft ⟨1062,by decide⟩) (atomRight ⟨1062,by decide⟩) := by
  have hs : atomSpan ⟨1062,by decide⟩ = 90 := by decide +kernel
  have hl : atomLeft ⟨1062,by decide⟩ = (⟨49,108,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1062,by decide⟩ = (⟨91,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1062_0_0j0
  · exact n1062_0_0j1
  · exact n1062_0_0j2
  · exact n1062_0_0j3
  · exact n1062_0_0j4
  · exact n1062_0_0j5
  · exact n1062_0_0j6
  · exact n1062_0_0j7
  · exact n1062_0_0j8
  · exact n1062_0_0j9
  · exact n1062_0_0j10
private theorem n1063_0_0j0 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨91,200,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_0_0v (by simp) n1063_0_0t0
private theorem n1063_0_0j1 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨91,200,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_0_0v (by simp) n1063_0_0t1
private theorem n1063_0_0j2 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨91,200,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_0_0v (by simp) n1063_0_0t2
private theorem n1063_0_0j3 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨91,200,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_0_0v (by simp) n1063_0_0t3
private theorem n1063_0_0j5 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨91,200,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_0_0v (by simp) n1063_0_0t5
private theorem n1063_0_0j6 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨91,200,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes91) n1063_0_0v (fun _ => activeSpan91) n1063_0_0t6
private theorem n1063_0_0j9 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨91,200,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_0_0v (by simp) n1063_0_0t9
private theorem n1063_1_0j7 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨91,200,by decide,by decide⟩ : ℚ) (⟨2459,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_1_0v (by simp) n1063_1_0t7
private theorem n1063_1_0j8 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨91,200,by decide,by decide⟩ : ℚ) (⟨2459,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_1_0v (by simp) n1063_1_0t8
private theorem n1063_1_0j10 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨91,200,by decide,by decide⟩ : ℚ) (⟨2459,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_1_0v (by simp) n1063_1_0t10
private theorem n1063_2_2j7 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨2459,5400,by decide,by decide⟩ : ℚ) (⟨2917,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_2_2v (by simp) n1063_2_2t7
private theorem n1063_2_2j8 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨2459,5400,by decide,by decide⟩ : ℚ) (⟨2917,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_2_2v (by simp) n1063_2_2t8
private theorem n1063_2_2j10 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨2459,5400,by decide,by decide⟩ : ℚ) (⟨2917,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_2_2v (by simp) n1063_2_2t10
private theorem n1063_3_6j7 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨2917,6400,by decide,by decide⟩ : ℚ) (⟨630413,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_3_6v (by simp) n1063_3_6t7
private theorem n1063_3_6j8 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨2917,6400,by decide,by decide⟩ : ℚ) (⟨630413,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_3_6v (by simp) n1063_3_6t8
private theorem n1063_3_6j10 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨2917,6400,by decide,by decide⟩ : ℚ) (⟨630413,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_3_6v (by simp) n1063_3_6t10
private theorem n1063_4_14j7 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨630413,1382400,by decide,by decide⟩ : ℚ) (⟨186843,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_4_14v (by simp) n1063_4_14t7
private theorem n1063_4_14j8 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨630413,1382400,by decide,by decide⟩ : ℚ) (⟨186843,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_4_14v (by simp) n1063_4_14t8
private theorem n1063_4_14j10 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨630413,1382400,by decide,by decide⟩ : ℚ) (⟨186843,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_4_14v (by simp) n1063_4_14t10
private theorem n1063_5_30j7 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨186843,409600,by decide,by decide⟩ : ℚ) (⟨40364081,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_5_30v (by simp) n1063_5_30t7
private theorem n1063_5_30j8 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨186843,409600,by decide,by decide⟩ : ℚ) (⟨40364081,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_5_30v (by simp) n1063_5_30t8
private theorem n1063_5_30j10 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨186843,409600,by decide,by decide⟩ : ℚ) (⟨40364081,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_5_30v (by simp) n1063_5_30t10
private theorem n1063_6_62j7 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨40364081,88473600,by decide,by decide⟩ : ℚ) (⟨11960627,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_6_62v (by simp) n1063_6_62t7
private theorem n1063_6_62j8 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨40364081,88473600,by decide,by decide⟩ : ℚ) (⟨11960627,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_6_62v (by simp) n1063_6_62t8
private theorem n1063_6_62j10 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨40364081,88473600,by decide,by decide⟩ : ℚ) (⟨11960627,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_6_62v (by simp) n1063_6_62t10
private theorem n1063_7_126j7 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨11960627,26214400,by decide,by decide⟩ : ℚ) (⟨2583593153,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_7_126v (by simp) n1063_7_126t7
private theorem n1063_7_126j8 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨11960627,26214400,by decide,by decide⟩ : ℚ) (⟨2583593153,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_7_126v (by simp) n1063_7_126t8
private theorem n1063_7_126j10 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨11960627,26214400,by decide,by decide⟩ : ℚ) (⟨2583593153,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_7_126v (by simp) n1063_7_126t10
private theorem n1063_8_254j7 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨2583593153,5662310400,by decide,by decide⟩ : ℚ) (⟨765523603,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_8_254v (by simp) n1063_8_254t7
private theorem n1063_8_254j8 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨2583593153,5662310400,by decide,by decide⟩ : ℚ) (⟨765523603,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_8_254v (by simp) n1063_8_254t8
private theorem n1063_8_254j10 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨2583593153,5662310400,by decide,by decide⟩ : ℚ) (⟨765523603,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_8_254v (by simp) n1063_8_254t10
private theorem n1063_8_255j7 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨765523603,1677721600,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_8_255v (by simp) n1063_8_255t7
private theorem n1063_8_255j8 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨765523603,1677721600,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_8_255v (by simp) n1063_8_255t8
private theorem n1063_8_255j10 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨765523603,1677721600,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1063_8_255v (by simp) n1063_8_255t10
private theorem n1063_7_127j7 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨2583593153,5662310400,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1063_8_254j7 n1063_8_255j7
private theorem n1063_7_127j8 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨2583593153,5662310400,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1063_8_254j8 n1063_8_255j8
private theorem n1063_7_127j10 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨2583593153,5662310400,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1063_8_254j10 n1063_8_255j10
private theorem n1063_6_63j7 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨11960627,26214400,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1063_7_126j7 n1063_7_127j7
private theorem n1063_6_63j8 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨11960627,26214400,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1063_7_126j8 n1063_7_127j8
private theorem n1063_6_63j10 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨11960627,26214400,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1063_7_126j10 n1063_7_127j10
private theorem n1063_5_31j7 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨40364081,88473600,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1063_6_62j7 n1063_6_63j7
private theorem n1063_5_31j8 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨40364081,88473600,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1063_6_62j8 n1063_6_63j8
private theorem n1063_5_31j10 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨40364081,88473600,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1063_6_62j10 n1063_6_63j10
private theorem n1063_4_15j7 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨186843,409600,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1063_5_30j7 n1063_5_31j7
private theorem n1063_4_15j8 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨186843,409600,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1063_5_30j8 n1063_5_31j8
private theorem n1063_4_15j10 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨186843,409600,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1063_5_30j10 n1063_5_31j10
private theorem n1063_3_7j7 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨630413,1382400,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1063_4_14j7 n1063_4_15j7
private theorem n1063_3_7j8 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨630413,1382400,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1063_4_14j8 n1063_4_15j8
private theorem n1063_3_7j10 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨630413,1382400,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1063_4_14j10 n1063_4_15j10
private theorem n1063_2_3j7 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨2917,6400,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1063_3_6j7 n1063_3_7j7
private theorem n1063_2_3j8 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨2917,6400,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1063_3_6j8 n1063_3_7j8
private theorem n1063_2_3j10 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨2917,6400,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1063_3_6j10 n1063_3_7j10
private theorem n1063_1_1j7 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨2459,5400,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1063_2_2j7 n1063_2_3j7
private theorem n1063_1_1j8 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨2459,5400,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1063_2_2j8 n1063_2_3j8
private theorem n1063_1_1j10 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨2459,5400,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1063_2_2j10 n1063_2_3j10
private theorem n1063_0_0j7 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨91,200,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1063_1_0j7 n1063_1_1j7
private theorem n1063_0_0j8 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨91,200,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1063_1_0j8 n1063_1_1j8
private theorem n1063_0_0j10 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨91,200,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1063_1_0j10 n1063_1_1j10
private theorem n1063_0_0j4 : SpanFeatureComponent (atomOwner ⟨1063,by decide⟩) 91 (⟨91,200,by decide,by decide⟩ : ℚ) (⟨308,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion98.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1063_valid endpointValue1064_valid endpointPass1063_4
theorem atomReplay1063 : Numerics.SpanFeatureBounds (atomOwner ⟨1063,by decide⟩) (atomSpan ⟨1063,by decide⟩) (atomLeft ⟨1063,by decide⟩) (atomRight ⟨1063,by decide⟩) := by
  have hs : atomSpan ⟨1063,by decide⟩ = 91 := by decide +kernel
  have hl : atomLeft ⟨1063,by decide⟩ = (⟨91,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1063,by decide⟩ = (⟨308,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1063_0_0j0
  · exact n1063_0_0j1
  · exact n1063_0_0j2
  · exact n1063_0_0j3
  · exact n1063_0_0j4
  · exact n1063_0_0j5
  · exact n1063_0_0j6
  · exact n1063_0_0j7
  · exact n1063_0_0j8
  · exact n1063_0_0j9
  · exact n1063_0_0j10
private theorem n1064_0_0j0 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_0_0v (by simp) n1064_0_0t0
private theorem n1064_0_0j1 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_0_0v (by simp) n1064_0_0t1
private theorem n1064_0_0j2 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_0_0v (by simp) n1064_0_0t2
private theorem n1064_0_0j3 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_0_0v (by simp) n1064_0_0t3
private theorem n1064_0_0j9 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_0_0v (by simp) n1064_0_0t9
private theorem n1064_3_0j5 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨78949,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_3_0v (by simp) n1064_3_0t5
private theorem n1064_3_0j6 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨78949,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes91) n1064_3_0v (fun _ => activeSpan91) n1064_3_0t6
private theorem n1064_9_0j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨20669923711,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_9_0v (by simp) n1064_9_0t7
private theorem n1064_9_0j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨20669923711,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_9_0v (by simp) n1064_9_0t8
private theorem n1064_9_0j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨20669923711,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_9_0v (by simp) n1064_9_0t10
private theorem n1064_9_1j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨20669923711,45298483200,by decide,by decide⟩ : ℚ) (⟨95695917,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_9_1v (by simp) n1064_9_1t7
private theorem n1064_9_1j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨20669923711,45298483200,by decide,by decide⟩ : ℚ) (⟨95695917,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_9_1v (by simp) n1064_9_1t8
private theorem n1064_9_1j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨20669923711,45298483200,by decide,by decide⟩ : ℚ) (⟨95695917,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_9_1v (by simp) n1064_9_1t10
private theorem n1064_8_0j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨95695917,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_9_0j7 n1064_9_1j7
private theorem n1064_8_0j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨95695917,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_9_0j8 n1064_9_1j8
private theorem n1064_8_0j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨95695917,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_9_0j10 n1064_9_1j10
private theorem n1064_8_1j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨95695917,209715200,by decide,by decide⟩ : ℚ) (⟨322986079,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_8_1v (by simp) n1064_8_1t7
private theorem n1064_8_1j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨95695917,209715200,by decide,by decide⟩ : ℚ) (⟨322986079,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_8_1v (by simp) n1064_8_1t8
private theorem n1064_8_1j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨95695917,209715200,by decide,by decide⟩ : ℚ) (⟨322986079,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_8_1v (by simp) n1064_8_1t10
private theorem n1064_7_0j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨322986079,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_8_0j7 n1064_8_1j7
private theorem n1064_7_0j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨322986079,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_8_0j8 n1064_8_1j8
private theorem n1064_7_0j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨322986079,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_8_0j10 n1064_8_1j10
private theorem n1064_7_1j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨322986079,707788800,by decide,by decide⟩ : ℚ) (⟨1495421,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_7_1v (by simp) n1064_7_1t7
private theorem n1064_7_1j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨322986079,707788800,by decide,by decide⟩ : ℚ) (⟨1495421,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_7_1v (by simp) n1064_7_1t8
private theorem n1064_7_1j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨322986079,707788800,by decide,by decide⟩ : ℚ) (⟨1495421,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_7_1v (by simp) n1064_7_1t10
private theorem n1064_6_0j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨1495421,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_7_0j7 n1064_7_1j7
private theorem n1064_6_0j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨1495421,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_7_0j8 n1064_7_1j8
private theorem n1064_6_0j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨1495421,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_7_0j10 n1064_7_1j10
private theorem n1064_6_1j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨1495421,3276800,by decide,by decide⟩ : ℚ) (⟨5047831,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_6_1v (by simp) n1064_6_1t7
private theorem n1064_6_1j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨1495421,3276800,by decide,by decide⟩ : ℚ) (⟨5047831,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_6_1v (by simp) n1064_6_1t8
private theorem n1064_6_1j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨1495421,3276800,by decide,by decide⟩ : ℚ) (⟨5047831,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_6_1v (by simp) n1064_6_1t10
private theorem n1064_5_0j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨5047831,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_6_0j7 n1064_6_1j7
private theorem n1064_5_0j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨5047831,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_6_0j8 n1064_6_1j8
private theorem n1064_5_0j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨5047831,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_6_0j10 n1064_6_1j10
private theorem n1064_5_1j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨5047831,11059200,by decide,by decide⟩ : ℚ) (⟨23377,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_5_1v (by simp) n1064_5_1t10
private theorem n1064_6_2j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨5047831,11059200,by decide,by decide⟩ : ℚ) (⟨40389013,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_6_2v (by simp) n1064_6_2t7
private theorem n1064_6_2j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨5047831,11059200,by decide,by decide⟩ : ℚ) (⟨40389013,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_6_2v (by simp) n1064_6_2t8
private theorem n1064_6_3j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨40389013,88473600,by decide,by decide⟩ : ℚ) (⟨23377,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_6_3v (by simp) n1064_6_3t7
private theorem n1064_6_3j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨40389013,88473600,by decide,by decide⟩ : ℚ) (⟨23377,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_6_3v (by simp) n1064_6_3t8
private theorem n1064_5_1j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨5047831,11059200,by decide,by decide⟩ : ℚ) (⟨23377,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_6_2j7 n1064_6_3j7
private theorem n1064_5_1j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨5047831,11059200,by decide,by decide⟩ : ℚ) (⟨23377,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_6_2j8 n1064_6_3j8
private theorem n1064_4_0j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨23377,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_5_0j7 n1064_5_1j7
private theorem n1064_4_0j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨23377,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_5_0j8 n1064_5_1j8
private theorem n1064_4_0j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨23377,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_5_0j10 n1064_5_1j10
private theorem n1064_4_1j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨23377,51200,by decide,by decide⟩ : ℚ) (⟨78949,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_4_1v (by simp) n1064_4_1t10
private theorem n1064_5_2j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨23377,51200,by decide,by decide⟩ : ℚ) (⟨5051069,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_5_2v (by simp) n1064_5_2t7
private theorem n1064_5_2j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨23377,51200,by decide,by decide⟩ : ℚ) (⟨5051069,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_5_2v (by simp) n1064_5_2t8
private theorem n1064_5_3j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨5051069,11059200,by decide,by decide⟩ : ℚ) (⟨78949,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_5_3v (by simp) n1064_5_3t7
private theorem n1064_5_3j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨5051069,11059200,by decide,by decide⟩ : ℚ) (⟨78949,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_5_3v (by simp) n1064_5_3t8
private theorem n1064_4_1j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨23377,51200,by decide,by decide⟩ : ℚ) (⟨78949,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_5_2j7 n1064_5_3j7
private theorem n1064_4_1j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨23377,51200,by decide,by decide⟩ : ℚ) (⟨78949,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_5_2j8 n1064_5_3j8
private theorem n1064_3_0j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨78949,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_4_0j7 n1064_4_1j7
private theorem n1064_3_0j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨78949,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_4_0j8 n1064_4_1j8
private theorem n1064_3_0j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨78949,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_4_0j10 n1064_4_1j10
private theorem n1064_3_1j5 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨78949,172800,by decide,by decide⟩ : ℚ) (⟨183,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_3_1v (by simp) n1064_3_1t5
private theorem n1064_3_1j6 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨78949,172800,by decide,by decide⟩ : ℚ) (⟨183,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes91) n1064_3_1v (fun _ => activeSpan91) n1064_3_1t6
private theorem n1064_3_1j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨78949,172800,by decide,by decide⟩ : ℚ) (⟨183,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_3_1v (by simp) n1064_3_1t10
private theorem n1064_4_2j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨78949,172800,by decide,by decide⟩ : ℚ) (⟨632017,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_4_2v (by simp) n1064_4_2t7
private theorem n1064_4_2j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨78949,172800,by decide,by decide⟩ : ℚ) (⟨632017,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_4_2v (by simp) n1064_4_2t8
private theorem n1064_4_3j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨632017,1382400,by decide,by decide⟩ : ℚ) (⟨183,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_4_3v (by simp) n1064_4_3t7
private theorem n1064_4_3j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨632017,1382400,by decide,by decide⟩ : ℚ) (⟨183,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_4_3v (by simp) n1064_4_3t8
private theorem n1064_3_1j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨78949,172800,by decide,by decide⟩ : ℚ) (⟨183,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_4_2j7 n1064_4_3j7
private theorem n1064_3_1j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨78949,172800,by decide,by decide⟩ : ℚ) (⟨183,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_4_2j8 n1064_4_3j8
private theorem n1064_2_0j5 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨183,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1064_3_0j5 n1064_3_1j5
private theorem n1064_2_0j6 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨183,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1064_3_0j6 n1064_3_1j6
private theorem n1064_2_0j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨183,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_3_0j7 n1064_3_1j7
private theorem n1064_2_0j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨183,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_3_0j8 n1064_3_1j8
private theorem n1064_2_0j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨183,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_3_0j10 n1064_3_1j10
private theorem n1064_2_1j5 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨183,400,by decide,by decide⟩ : ℚ) (⟨2477,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_2_1v (by simp) n1064_2_1t5
private theorem n1064_2_1j6 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨183,400,by decide,by decide⟩ : ℚ) (⟨2477,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes91) n1064_2_1v (fun _ => activeSpan91) n1064_2_1t6
private theorem n1064_2_1j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨183,400,by decide,by decide⟩ : ℚ) (⟨2477,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_2_1v (by simp) n1064_2_1t7
private theorem n1064_2_1j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨183,400,by decide,by decide⟩ : ℚ) (⟨2477,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_2_1v (by simp) n1064_2_1t8
private theorem n1064_2_1j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨183,400,by decide,by decide⟩ : ℚ) (⟨2477,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_2_1v (by simp) n1064_2_1t10
private theorem n1064_1_0j5 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨2477,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1064_2_0j5 n1064_2_1j5
private theorem n1064_1_0j6 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨2477,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1064_2_0j6 n1064_2_1j6
private theorem n1064_1_0j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨2477,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_2_0j7 n1064_2_1j7
private theorem n1064_1_0j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨2477,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_2_0j8 n1064_2_1j8
private theorem n1064_1_0j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨2477,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_2_0j10 n1064_2_1j10
private theorem n1064_1_1j5 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨2477,5400,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_1_1v (by simp) n1064_1_1t5
private theorem n1064_2_2j6 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨2477,5400,by decide,by decide⟩ : ℚ) (⟨1241,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes91) n1064_2_2v (fun _ => activeSpan91) n1064_2_2t6
private theorem n1064_3_4j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨2477,5400,by decide,by decide⟩ : ℚ) (⟨2939,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_3_4v (by simp) n1064_3_4t7
private theorem n1064_3_4j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨2477,5400,by decide,by decide⟩ : ℚ) (⟨2939,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_3_4v (by simp) n1064_3_4t8
private theorem n1064_3_4j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨2477,5400,by decide,by decide⟩ : ℚ) (⟨2939,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_3_4v (by simp) n1064_3_4t10
private theorem n1064_3_5j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨2939,6400,by decide,by decide⟩ : ℚ) (⟨1241,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_3_5v (by simp) n1064_3_5t10
private theorem n1064_4_10j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨2939,6400,by decide,by decide⟩ : ℚ) (⟨635129,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_4_10v (by simp) n1064_4_10t7
private theorem n1064_4_10j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨2939,6400,by decide,by decide⟩ : ℚ) (⟨635129,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_4_10v (by simp) n1064_4_10t8
private theorem n1064_4_11j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨635129,1382400,by decide,by decide⟩ : ℚ) (⟨1241,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_4_11v (by simp) n1064_4_11t7
private theorem n1064_4_11j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨635129,1382400,by decide,by decide⟩ : ℚ) (⟨1241,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_4_11v (by simp) n1064_4_11t8
private theorem n1064_3_5j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨2939,6400,by decide,by decide⟩ : ℚ) (⟨1241,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_4_10j7 n1064_4_11j7
private theorem n1064_3_5j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨2939,6400,by decide,by decide⟩ : ℚ) (⟨1241,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_4_10j8 n1064_4_11j8
private theorem n1064_2_2j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨2477,5400,by decide,by decide⟩ : ℚ) (⟨1241,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_3_4j7 n1064_3_5j7
private theorem n1064_2_2j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨2477,5400,by decide,by decide⟩ : ℚ) (⟨1241,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_3_4j8 n1064_3_5j8
private theorem n1064_2_2j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨2477,5400,by decide,by decide⟩ : ℚ) (⟨1241,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_3_4j10 n1064_3_5j10
private theorem n1064_2_3j6 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨1241,2700,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes91) n1064_2_3v (fun _ => activeSpan91) n1064_2_3t6
private theorem n1064_4_12j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨1241,2700,by decide,by decide⟩ : ℚ) (⟨23541,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_4_12v (by simp) n1064_4_12t7
private theorem n1064_4_12j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨1241,2700,by decide,by decide⟩ : ℚ) (⟨23541,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_4_12v (by simp) n1064_4_12t8
private theorem n1064_4_12j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨1241,2700,by decide,by decide⟩ : ℚ) (⟨23541,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_4_12v (by simp) n1064_4_12t10
private theorem n1064_4_13j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨23541,51200,by decide,by decide⟩ : ℚ) (⟨79471,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_4_13v (by simp) n1064_4_13t10
private theorem n1064_5_26j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨23541,51200,by decide,by decide⟩ : ℚ) (⟨5085557,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_5_26v (by simp) n1064_5_26t7
private theorem n1064_5_26j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨23541,51200,by decide,by decide⟩ : ℚ) (⟨5085557,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_5_26v (by simp) n1064_5_26t8
private theorem n1064_5_27j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨5085557,11059200,by decide,by decide⟩ : ℚ) (⟨79471,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_5_27v (by simp) n1064_5_27t7
private theorem n1064_5_27j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨5085557,11059200,by decide,by decide⟩ : ℚ) (⟨79471,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_5_27v (by simp) n1064_5_27t8
private theorem n1064_4_13j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨23541,51200,by decide,by decide⟩ : ℚ) (⟨79471,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_5_26j7 n1064_5_27j7
private theorem n1064_4_13j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨23541,51200,by decide,by decide⟩ : ℚ) (⟨79471,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_5_26j8 n1064_5_27j8
private theorem n1064_3_6j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨1241,2700,by decide,by decide⟩ : ℚ) (⟨79471,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_4_12j7 n1064_4_13j7
private theorem n1064_3_6j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨1241,2700,by decide,by decide⟩ : ℚ) (⟨79471,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_4_12j8 n1064_4_13j8
private theorem n1064_3_6j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨1241,2700,by decide,by decide⟩ : ℚ) (⟨79471,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_4_12j10 n1064_4_13j10
private theorem n1064_5_28j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨79471,172800,by decide,by decide⟩ : ℚ) (⟨188393,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_5_28v (by simp) n1064_5_28t7
private theorem n1064_5_28j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨79471,172800,by decide,by decide⟩ : ℚ) (⟨188393,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_5_28v (by simp) n1064_5_28t8
private theorem n1064_5_28j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨79471,172800,by decide,by decide⟩ : ℚ) (⟨188393,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_5_28v (by simp) n1064_5_28t10
private theorem n1064_5_29j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨188393,409600,by decide,by decide⟩ : ℚ) (⟨635869,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_5_29v (by simp) n1064_5_29t10
private theorem n1064_6_58j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨188393,409600,by decide,by decide⟩ : ℚ) (⟨40694381,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_6_58v (by simp) n1064_6_58t7
private theorem n1064_6_58j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨188393,409600,by decide,by decide⟩ : ℚ) (⟨40694381,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_6_58v (by simp) n1064_6_58t8
private theorem n1064_6_59j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨40694381,88473600,by decide,by decide⟩ : ℚ) (⟨635869,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_6_59v (by simp) n1064_6_59t7
private theorem n1064_6_59j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨40694381,88473600,by decide,by decide⟩ : ℚ) (⟨635869,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_6_59v (by simp) n1064_6_59t8
private theorem n1064_5_29j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨188393,409600,by decide,by decide⟩ : ℚ) (⟨635869,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_6_58j7 n1064_6_59j7
private theorem n1064_5_29j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨188393,409600,by decide,by decide⟩ : ℚ) (⟨635869,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_6_58j8 n1064_6_59j8
private theorem n1064_4_14j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨79471,172800,by decide,by decide⟩ : ℚ) (⟨635869,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_5_28j7 n1064_5_29j7
private theorem n1064_4_14j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨79471,172800,by decide,by decide⟩ : ℚ) (⟨635869,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_5_28j8 n1064_5_29j8
private theorem n1064_4_14j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨79471,172800,by decide,by decide⟩ : ℚ) (⟨635869,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_5_28j10 n1064_5_29j10
private theorem n1064_6_60j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨635869,1382400,by decide,by decide⟩ : ℚ) (⟨1507281,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_6_60v (by simp) n1064_6_60t7
private theorem n1064_6_60j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨635869,1382400,by decide,by decide⟩ : ℚ) (⟨1507281,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_6_60v (by simp) n1064_6_60t8
private theorem n1064_6_60j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨635869,1382400,by decide,by decide⟩ : ℚ) (⟨1507281,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_6_60v (by simp) n1064_6_60t10
private theorem n1064_6_61j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨1507281,3276800,by decide,by decide⟩ : ℚ) (⟨5087161,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_6_61v (by simp) n1064_6_61t8
private theorem n1064_6_61j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨1507281,3276800,by decide,by decide⟩ : ℚ) (⟨5087161,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_6_61v (by simp) n1064_6_61t10
private theorem n1064_7_122j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨1507281,3276800,by decide,by decide⟩ : ℚ) (⟨325575773,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_7_122v (by simp) n1064_7_122t7
private theorem n1064_7_123j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨325575773,707788800,by decide,by decide⟩ : ℚ) (⟨5087161,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_7_123v (by simp) n1064_7_123t7
private theorem n1064_6_61j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨1507281,3276800,by decide,by decide⟩ : ℚ) (⟨5087161,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_7_122j7 n1064_7_123j7
private theorem n1064_5_30j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨635869,1382400,by decide,by decide⟩ : ℚ) (⟨5087161,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_6_60j7 n1064_6_61j7
private theorem n1064_5_30j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨635869,1382400,by decide,by decide⟩ : ℚ) (⟨5087161,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_6_60j8 n1064_6_61j8
private theorem n1064_5_30j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨635869,1382400,by decide,by decide⟩ : ℚ) (⟨5087161,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_6_60j10 n1064_6_61j10
private theorem n1064_7_124j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨5087161,11059200,by decide,by decide⟩ : ℚ) (⟨12058529,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_7_124v (by simp) n1064_7_124t7
private theorem n1064_7_124j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨5087161,11059200,by decide,by decide⟩ : ℚ) (⟨12058529,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_7_124v (by simp) n1064_7_124t8
private theorem n1064_7_124j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨5087161,11059200,by decide,by decide⟩ : ℚ) (⟨12058529,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_7_124v (by simp) n1064_7_124t10
private theorem n1064_7_125j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨12058529,26214400,by decide,by decide⟩ : ℚ) (⟨40697713,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_7_125v (by simp) n1064_7_125t7
private theorem n1064_7_125j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨12058529,26214400,by decide,by decide⟩ : ℚ) (⟨40697713,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_7_125v (by simp) n1064_7_125t8
private theorem n1064_7_125j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨12058529,26214400,by decide,by decide⟩ : ℚ) (⟨40697713,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_7_125v (by simp) n1064_7_125t10
private theorem n1064_6_62j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨5087161,11059200,by decide,by decide⟩ : ℚ) (⟨40697713,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_7_124j7 n1064_7_125j7
private theorem n1064_6_62j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨5087161,11059200,by decide,by decide⟩ : ℚ) (⟨40697713,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_7_124j8 n1064_7_125j8
private theorem n1064_6_62j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨5087161,11059200,by decide,by decide⟩ : ℚ) (⟨40697713,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_7_124j10 n1064_7_125j10
private theorem n1064_6_63j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨40697713,88473600,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_6_63v (by simp) n1064_6_63t8
private theorem n1064_8_252j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨40697713,88473600,by decide,by decide⟩ : ℚ) (⟨96468801,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_8_252v (by simp) n1064_8_252t7
private theorem n1064_8_252j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨40697713,88473600,by decide,by decide⟩ : ℚ) (⟨96468801,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_8_252v (by simp) n1064_8_252t10
private theorem n1064_8_253j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨96468801,209715200,by decide,by decide⟩ : ℚ) (⟨325582561,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_8_253v (by simp) n1064_8_253t7
private theorem n1064_8_253j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨96468801,209715200,by decide,by decide⟩ : ℚ) (⟨325582561,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_8_253v (by simp) n1064_8_253t10
private theorem n1064_7_126j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨40697713,88473600,by decide,by decide⟩ : ℚ) (⟨325582561,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_8_252j7 n1064_8_253j7
private theorem n1064_7_126j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨40697713,88473600,by decide,by decide⟩ : ℚ) (⟨325582561,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_8_252j10 n1064_8_253j10
private theorem n1064_8_254j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨325582561,707788800,by decide,by decide⟩ : ℚ) (⟨2604662209,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_8_254v (by simp) n1064_8_254t7
private theorem n1064_8_254j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨325582561,707788800,by decide,by decide⟩ : ℚ) (⟨2604662209,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_8_254v (by simp) n1064_8_254t10
private theorem n1064_8_255j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨2604662209,5662310400,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_8_255v (by simp) n1064_8_255t7
private theorem n1064_8_255j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨2604662209,5662310400,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1064_8_255v (by simp) n1064_8_255t10
private theorem n1064_7_127j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨325582561,707788800,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_8_254j7 n1064_8_255j7
private theorem n1064_7_127j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨325582561,707788800,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_8_254j10 n1064_8_255j10
private theorem n1064_6_63j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨40697713,88473600,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_7_126j7 n1064_7_127j7
private theorem n1064_6_63j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨40697713,88473600,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_7_126j10 n1064_7_127j10
private theorem n1064_5_31j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨5087161,11059200,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_6_62j7 n1064_6_63j7
private theorem n1064_5_31j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨5087161,11059200,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_6_62j8 n1064_6_63j8
private theorem n1064_5_31j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨5087161,11059200,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_6_62j10 n1064_6_63j10
private theorem n1064_4_15j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨635869,1382400,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_5_30j7 n1064_5_31j7
private theorem n1064_4_15j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨635869,1382400,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_5_30j8 n1064_5_31j8
private theorem n1064_4_15j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨635869,1382400,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_5_30j10 n1064_5_31j10
private theorem n1064_3_7j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨79471,172800,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_4_14j7 n1064_4_15j7
private theorem n1064_3_7j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨79471,172800,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_4_14j8 n1064_4_15j8
private theorem n1064_3_7j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨79471,172800,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_4_14j10 n1064_4_15j10
private theorem n1064_2_3j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨1241,2700,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_3_6j7 n1064_3_7j7
private theorem n1064_2_3j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨1241,2700,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_3_6j8 n1064_3_7j8
private theorem n1064_2_3j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨1241,2700,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_3_6j10 n1064_3_7j10
private theorem n1064_1_1j6 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨2477,5400,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1064_2_2j6 n1064_2_3j6
private theorem n1064_1_1j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨2477,5400,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_2_2j7 n1064_2_3j7
private theorem n1064_1_1j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨2477,5400,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_2_2j8 n1064_2_3j8
private theorem n1064_1_1j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨2477,5400,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_2_2j10 n1064_2_3j10
private theorem n1064_0_0j5 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1064_1_0j5 n1064_1_1j5
private theorem n1064_0_0j6 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1064_1_0j6 n1064_1_1j6
private theorem n1064_0_0j7 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1064_1_0j7 n1064_1_1j7
private theorem n1064_0_0j8 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1064_1_0j8 n1064_1_1j8
private theorem n1064_0_0j10 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1064_1_0j10 n1064_1_1j10
private theorem n1064_0_0j4 : SpanFeatureComponent (atomOwner ⟨1064,by decide⟩) 91 (⟨308,675,by decide,by decide⟩ : ℚ) (⟨23,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion98.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1064_valid endpointValue1065_valid endpointPass1064_4
theorem atomReplay1064 : Numerics.SpanFeatureBounds (atomOwner ⟨1064,by decide⟩) (atomSpan ⟨1064,by decide⟩) (atomLeft ⟨1064,by decide⟩) (atomRight ⟨1064,by decide⟩) := by
  have hs : atomSpan ⟨1064,by decide⟩ = 91 := by decide +kernel
  have hl : atomLeft ⟨1064,by decide⟩ = (⟨308,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1064,by decide⟩ = (⟨23,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1064_0_0j0
  · exact n1064_0_0j1
  · exact n1064_0_0j2
  · exact n1064_0_0j3
  · exact n1064_0_0j4
  · exact n1064_0_0j5
  · exact n1064_0_0j6
  · exact n1064_0_0j7
  · exact n1064_0_0j8
  · exact n1064_0_0j9
  · exact n1064_0_0j10
private theorem n1065_0_0j0 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_0_0v (by simp) n1065_0_0t0
private theorem n1065_0_0j1 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_0_0v (by simp) n1065_0_0t1
private theorem n1065_0_0j2 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_0_0v (by simp) n1065_0_0t2
private theorem n1065_0_0j3 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_0_0v (by simp) n1065_0_0t3
private theorem n1065_0_0j9 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_0_0v (by simp) n1065_0_0t9
private theorem n1065_2_0j6 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨1243,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes92) n1065_2_0v (fun _ => activeSpan92) n1065_2_0t6
private theorem n1065_4_0j5 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨635939,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_4_0v (by simp) n1065_4_0t5
private theorem n1065_7_0j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨65116627,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_7_0v (by simp) n1065_7_0t7
private theorem n1065_7_0j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨65116627,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_7_0v (by simp) n1065_7_0t8
private theorem n1065_8_0j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨2604663359,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_8_0v (by simp) n1065_8_0t10
private theorem n1065_8_1j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨2604663359,5662310400,by decide,by decide⟩ : ℚ) (⟨65116627,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_8_1v (by simp) n1065_8_1t10
private theorem n1065_7_0j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨65116627,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_8_0j10 n1065_8_1j10
private theorem n1065_7_1j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨65116627,141557760,by decide,by decide⟩ : ℚ) (⟨40697999,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_7_1v (by simp) n1065_7_1t8
private theorem n1065_8_2j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨65116627,141557760,by decide,by decide⟩ : ℚ) (⟨96469183,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_8_2v (by simp) n1065_8_2t7
private theorem n1065_8_2j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨65116627,141557760,by decide,by decide⟩ : ℚ) (⟨96469183,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_8_2v (by simp) n1065_8_2t10
private theorem n1065_8_3j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨96469183,209715200,by decide,by decide⟩ : ℚ) (⟨40697999,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_8_3v (by simp) n1065_8_3t7
private theorem n1065_8_3j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨96469183,209715200,by decide,by decide⟩ : ℚ) (⟨40697999,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_8_3v (by simp) n1065_8_3t10
private theorem n1065_7_1j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨65116627,141557760,by decide,by decide⟩ : ℚ) (⟨40697999,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_8_2j7 n1065_8_3j7
private theorem n1065_7_1j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨65116627,141557760,by decide,by decide⟩ : ℚ) (⟨40697999,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_8_2j10 n1065_8_3j10
private theorem n1065_6_0j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨40697999,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_7_0j7 n1065_7_1j7
private theorem n1065_6_0j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨40697999,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_7_0j8 n1065_7_1j8
private theorem n1065_6_0j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨40697999,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_7_0j10 n1065_7_1j10
private theorem n1065_7_2j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨40697999,88473600,by decide,by decide⟩ : ℚ) (⟨12058719,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_7_2v (by simp) n1065_7_2t7
private theorem n1065_7_2j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨40697999,88473600,by decide,by decide⟩ : ℚ) (⟨12058719,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_7_2v (by simp) n1065_7_2t8
private theorem n1065_7_2j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨40697999,88473600,by decide,by decide⟩ : ℚ) (⟨12058719,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_7_2v (by simp) n1065_7_2t10
private theorem n1065_7_3j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨12058719,26214400,by decide,by decide⟩ : ℚ) (⟨5087303,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_7_3v (by simp) n1065_7_3t7
private theorem n1065_7_3j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨12058719,26214400,by decide,by decide⟩ : ℚ) (⟨5087303,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_7_3v (by simp) n1065_7_3t8
private theorem n1065_7_3j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨12058719,26214400,by decide,by decide⟩ : ℚ) (⟨5087303,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_7_3v (by simp) n1065_7_3t10
private theorem n1065_6_1j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨40697999,88473600,by decide,by decide⟩ : ℚ) (⟨5087303,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_7_2j7 n1065_7_3j7
private theorem n1065_6_1j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨40697999,88473600,by decide,by decide⟩ : ℚ) (⟨5087303,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_7_2j8 n1065_7_3j8
private theorem n1065_6_1j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨40697999,88473600,by decide,by decide⟩ : ℚ) (⟨5087303,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_7_2j10 n1065_7_3j10
private theorem n1065_5_0j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨5087303,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_6_0j7 n1065_6_1j7
private theorem n1065_5_0j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨5087303,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_6_0j8 n1065_6_1j8
private theorem n1065_5_0j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨5087303,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_6_0j10 n1065_6_1j10
private theorem n1065_6_2j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨5087303,11059200,by decide,by decide⟩ : ℚ) (⟨60295,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_6_2v (by simp) n1065_6_2t8
private theorem n1065_6_2j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨5087303,11059200,by decide,by decide⟩ : ℚ) (⟨60295,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_6_2v (by simp) n1065_6_2t10
private theorem n1065_7_4j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨5087303,11059200,by decide,by decide⟩ : ℚ) (⟨325589923,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_7_4v (by simp) n1065_7_4t7
private theorem n1065_7_5j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨325589923,707788800,by decide,by decide⟩ : ℚ) (⟨60295,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_7_5v (by simp) n1065_7_5t7
private theorem n1065_6_2j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨5087303,11059200,by decide,by decide⟩ : ℚ) (⟨60295,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_7_4j7 n1065_7_5j7
private theorem n1065_6_3j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨60295,131072,by decide,by decide⟩ : ℚ) (⟨635939,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_6_3v (by simp) n1065_6_3t7
private theorem n1065_6_3j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨60295,131072,by decide,by decide⟩ : ℚ) (⟨635939,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_6_3v (by simp) n1065_6_3t8
private theorem n1065_6_3j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨60295,131072,by decide,by decide⟩ : ℚ) (⟨635939,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_6_3v (by simp) n1065_6_3t10
private theorem n1065_5_1j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨5087303,11059200,by decide,by decide⟩ : ℚ) (⟨635939,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_6_2j7 n1065_6_3j7
private theorem n1065_5_1j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨5087303,11059200,by decide,by decide⟩ : ℚ) (⟨635939,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_6_2j8 n1065_6_3j8
private theorem n1065_5_1j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨5087303,11059200,by decide,by decide⟩ : ℚ) (⟨635939,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_6_2j10 n1065_6_3j10
private theorem n1065_4_0j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨635939,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_5_0j7 n1065_5_1j7
private theorem n1065_4_0j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨635939,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_5_0j8 n1065_5_1j8
private theorem n1065_4_0j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨635939,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_5_0j10 n1065_5_1j10
private theorem n1065_4_1j5 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨635939,1382400,by decide,by decide⟩ : ℚ) (⟨15901,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_4_1v (by simp) n1065_4_1t5
private theorem n1065_5_2j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨635939,1382400,by decide,by decide⟩ : ℚ) (⟨188439,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_5_2v (by simp) n1065_5_2t10
private theorem n1065_6_4j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨635939,1382400,by decide,by decide⟩ : ℚ) (⟨40701331,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_6_4v (by simp) n1065_6_4t7
private theorem n1065_6_4j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨635939,1382400,by decide,by decide⟩ : ℚ) (⟨40701331,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_6_4v (by simp) n1065_6_4t8
private theorem n1065_6_5j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨40701331,88473600,by decide,by decide⟩ : ℚ) (⟨188439,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_6_5v (by simp) n1065_6_5t7
private theorem n1065_6_5j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨40701331,88473600,by decide,by decide⟩ : ℚ) (⟨188439,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_6_5v (by simp) n1065_6_5t8
private theorem n1065_5_2j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨635939,1382400,by decide,by decide⟩ : ℚ) (⟨188439,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_6_4j7 n1065_6_5j7
private theorem n1065_5_2j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨635939,1382400,by decide,by decide⟩ : ℚ) (⟨188439,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_6_4j8 n1065_6_5j8
private theorem n1065_5_3j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨188439,409600,by decide,by decide⟩ : ℚ) (⟨15901,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_5_3v (by simp) n1065_5_3t7
private theorem n1065_5_3j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨188439,409600,by decide,by decide⟩ : ℚ) (⟨15901,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_5_3v (by simp) n1065_5_3t8
private theorem n1065_5_3j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨188439,409600,by decide,by decide⟩ : ℚ) (⟨15901,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_5_3v (by simp) n1065_5_3t10
private theorem n1065_4_1j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨635939,1382400,by decide,by decide⟩ : ℚ) (⟨15901,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_5_2j7 n1065_5_3j7
private theorem n1065_4_1j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨635939,1382400,by decide,by decide⟩ : ℚ) (⟨15901,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_5_2j8 n1065_5_3j8
private theorem n1065_4_1j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨635939,1382400,by decide,by decide⟩ : ℚ) (⟨15901,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_5_2j10 n1065_5_3j10
private theorem n1065_3_0j5 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨15901,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1065_4_0j5 n1065_4_1j5
private theorem n1065_3_0j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨15901,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_4_0j7 n1065_4_1j7
private theorem n1065_3_0j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨15901,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_4_0j8 n1065_4_1j8
private theorem n1065_3_0j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨15901,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_4_0j10 n1065_4_1j10
private theorem n1065_3_1j5 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨15901,34560,by decide,by decide⟩ : ℚ) (⟨1243,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_3_1v (by simp) n1065_3_1t5
private theorem n1065_4_2j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨15901,34560,by decide,by decide⟩ : ℚ) (⟨23563,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_4_2v (by simp) n1065_4_2t10
private theorem n1065_5_4j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨15901,34560,by decide,by decide⟩ : ℚ) (⟨5088907,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_5_4v (by simp) n1065_5_4t7
private theorem n1065_5_4j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨15901,34560,by decide,by decide⟩ : ℚ) (⟨5088907,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_5_4v (by simp) n1065_5_4t8
private theorem n1065_5_5j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨5088907,11059200,by decide,by decide⟩ : ℚ) (⟨23563,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_5_5v (by simp) n1065_5_5t7
private theorem n1065_5_5j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨5088907,11059200,by decide,by decide⟩ : ℚ) (⟨23563,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_5_5v (by simp) n1065_5_5t8
private theorem n1065_4_2j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨15901,34560,by decide,by decide⟩ : ℚ) (⟨23563,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_5_4j7 n1065_5_5j7
private theorem n1065_4_2j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨15901,34560,by decide,by decide⟩ : ℚ) (⟨23563,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_5_4j8 n1065_5_5j8
private theorem n1065_4_3j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23563,51200,by decide,by decide⟩ : ℚ) (⟨1243,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_4_3v (by simp) n1065_4_3t7
private theorem n1065_4_3j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23563,51200,by decide,by decide⟩ : ℚ) (⟨1243,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_4_3v (by simp) n1065_4_3t8
private theorem n1065_4_3j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23563,51200,by decide,by decide⟩ : ℚ) (⟨1243,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_4_3v (by simp) n1065_4_3t10
private theorem n1065_3_1j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨15901,34560,by decide,by decide⟩ : ℚ) (⟨1243,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_4_2j7 n1065_4_3j7
private theorem n1065_3_1j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨15901,34560,by decide,by decide⟩ : ℚ) (⟨1243,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_4_2j8 n1065_4_3j8
private theorem n1065_3_1j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨15901,34560,by decide,by decide⟩ : ℚ) (⟨1243,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_4_2j10 n1065_4_3j10
private theorem n1065_2_0j5 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨1243,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1065_3_0j5 n1065_3_1j5
private theorem n1065_2_0j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨1243,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_3_0j7 n1065_3_1j7
private theorem n1065_2_0j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨1243,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_3_0j8 n1065_3_1j8
private theorem n1065_2_0j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨1243,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_3_0j10 n1065_3_1j10
private theorem n1065_2_1j5 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨1243,2700,by decide,by decide⟩ : ℚ) (⟨2491,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_2_1v (by simp) n1065_2_1t5
private theorem n1065_2_1j6 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨1243,2700,by decide,by decide⟩ : ℚ) (⟨2491,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes92) n1065_2_1v (fun _ => activeSpan92) n1065_2_1t6
private theorem n1065_3_2j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨1243,2700,by decide,by decide⟩ : ℚ) (⟨2949,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_3_2v (by simp) n1065_3_2t10
private theorem n1065_4_4j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨1243,2700,by decide,by decide⟩ : ℚ) (⟨636679,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_4_4v (by simp) n1065_4_4t7
private theorem n1065_4_4j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨1243,2700,by decide,by decide⟩ : ℚ) (⟨636679,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_4_4v (by simp) n1065_4_4t8
private theorem n1065_4_5j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨636679,1382400,by decide,by decide⟩ : ℚ) (⟨2949,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_4_5v (by simp) n1065_4_5t7
private theorem n1065_4_5j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨636679,1382400,by decide,by decide⟩ : ℚ) (⟨2949,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_4_5v (by simp) n1065_4_5t8
private theorem n1065_3_2j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨1243,2700,by decide,by decide⟩ : ℚ) (⟨2949,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_4_4j7 n1065_4_5j7
private theorem n1065_3_2j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨1243,2700,by decide,by decide⟩ : ℚ) (⟨2949,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_4_4j8 n1065_4_5j8
private theorem n1065_3_3j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨2949,6400,by decide,by decide⟩ : ℚ) (⟨2491,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_3_3v (by simp) n1065_3_3t7
private theorem n1065_3_3j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨2949,6400,by decide,by decide⟩ : ℚ) (⟨2491,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_3_3v (by simp) n1065_3_3t8
private theorem n1065_3_3j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨2949,6400,by decide,by decide⟩ : ℚ) (⟨2491,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_3_3v (by simp) n1065_3_3t10
private theorem n1065_2_1j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨1243,2700,by decide,by decide⟩ : ℚ) (⟨2491,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_3_2j7 n1065_3_3j7
private theorem n1065_2_1j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨1243,2700,by decide,by decide⟩ : ℚ) (⟨2491,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_3_2j8 n1065_3_3j8
private theorem n1065_2_1j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨1243,2700,by decide,by decide⟩ : ℚ) (⟨2491,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_3_2j10 n1065_3_3j10
private theorem n1065_1_0j5 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨2491,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1065_2_0j5 n1065_2_1j5
private theorem n1065_1_0j6 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨2491,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1065_2_0j6 n1065_2_1j6
private theorem n1065_1_0j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨2491,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_2_0j7 n1065_2_1j7
private theorem n1065_1_0j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨2491,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_2_0j8 n1065_2_1j8
private theorem n1065_1_0j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨2491,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_2_0j10 n1065_2_1j10
private theorem n1065_1_1j5 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨2491,5400,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_1_1v (by simp) n1065_1_1t5
private theorem n1065_2_2j6 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨2491,5400,by decide,by decide⟩ : ℚ) (⟨37,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes92) n1065_2_2v (fun _ => activeSpan92) n1065_2_2t6
private theorem n1065_2_2j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨2491,5400,by decide,by decide⟩ : ℚ) (⟨37,80,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_2_2v (by simp) n1065_2_2t7
private theorem n1065_2_2j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨2491,5400,by decide,by decide⟩ : ℚ) (⟨37,80,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_2_2v (by simp) n1065_2_2t8
private theorem n1065_2_2j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨2491,5400,by decide,by decide⟩ : ℚ) (⟨37,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_2_2v (by simp) n1065_2_2t10
private theorem n1065_2_3j6 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨37,80,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes92) n1065_2_3v (fun _ => activeSpan92) n1065_2_3t6
private theorem n1065_3_6j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨37,80,by decide,by decide⟩ : ℚ) (⟨80027,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_3_6v (by simp) n1065_3_6t7
private theorem n1065_3_6j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨37,80,by decide,by decide⟩ : ℚ) (⟨80027,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_3_6v (by simp) n1065_3_6t8
private theorem n1065_3_6j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨37,80,by decide,by decide⟩ : ℚ) (⟨80027,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_3_6v (by simp) n1065_3_6t10
private theorem n1065_4_14j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨80027,172800,by decide,by decide⟩ : ℚ) (⟨23727,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_4_14v (by simp) n1065_4_14t7
private theorem n1065_4_14j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨80027,172800,by decide,by decide⟩ : ℚ) (⟨23727,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_4_14v (by simp) n1065_4_14t8
private theorem n1065_4_14j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨80027,172800,by decide,by decide⟩ : ℚ) (⟨23727,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_4_14v (by simp) n1065_4_14t10
private theorem n1065_5_30j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23727,51200,by decide,by decide⟩ : ℚ) (⟨5126633,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_5_30v (by simp) n1065_5_30t7
private theorem n1065_5_30j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23727,51200,by decide,by decide⟩ : ℚ) (⟨5126633,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_5_30v (by simp) n1065_5_30t8
private theorem n1065_5_30j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23727,51200,by decide,by decide⟩ : ℚ) (⟨5126633,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_5_30v (by simp) n1065_5_30t10
private theorem n1065_6_62j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨5126633,11059200,by decide,by decide⟩ : ℚ) (⟨303847,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_6_62v (by simp) n1065_6_62t7
private theorem n1065_6_62j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨5126633,11059200,by decide,by decide⟩ : ℚ) (⟨303847,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_6_62v (by simp) n1065_6_62t8
private theorem n1065_6_62j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨5126633,11059200,by decide,by decide⟩ : ℚ) (⟨303847,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_6_62v (by simp) n1065_6_62t10
private theorem n1065_7_126j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨303847,655360,by decide,by decide⟩ : ℚ) (⟨328179617,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_7_126v (by simp) n1065_7_126t7
private theorem n1065_7_126j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨303847,655360,by decide,by decide⟩ : ℚ) (⟨328179617,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_7_126v (by simp) n1065_7_126t8
private theorem n1065_7_126j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨303847,655360,by decide,by decide⟩ : ℚ) (⟨328179617,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_7_126v (by simp) n1065_7_126t10
private theorem n1065_8_254j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨328179617,707788800,by decide,by decide⟩ : ℚ) (⟨97242067,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_8_254v (by simp) n1065_8_254t7
private theorem n1065_8_254j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨328179617,707788800,by decide,by decide⟩ : ℚ) (⟨97242067,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_8_254v (by simp) n1065_8_254t8
private theorem n1065_8_254j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨328179617,707788800,by decide,by decide⟩ : ℚ) (⟨97242067,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_8_254v (by simp) n1065_8_254t10
private theorem n1065_9_510j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨97242067,209715200,by decide,by decide⟩ : ℚ) (⟨21004680833,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_9_510v (by simp) n1065_9_510t7
private theorem n1065_9_510j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨97242067,209715200,by decide,by decide⟩ : ℚ) (⟨21004680833,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_9_510v (by simp) n1065_9_510t8
private theorem n1065_9_510j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨97242067,209715200,by decide,by decide⟩ : ℚ) (⟨21004680833,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_9_510v (by simp) n1065_9_510t10
private theorem n1065_9_511j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨21004680833,45298483200,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_9_511v (by simp) n1065_9_511t7
private theorem n1065_9_511j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨21004680833,45298483200,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_9_511v (by simp) n1065_9_511t8
private theorem n1065_9_511j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨21004680833,45298483200,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1065_9_511v (by simp) n1065_9_511t10
private theorem n1065_8_255j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨97242067,209715200,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_9_510j7 n1065_9_511j7
private theorem n1065_8_255j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨97242067,209715200,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_9_510j8 n1065_9_511j8
private theorem n1065_8_255j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨97242067,209715200,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_9_510j10 n1065_9_511j10
private theorem n1065_7_127j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨328179617,707788800,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_8_254j7 n1065_8_255j7
private theorem n1065_7_127j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨328179617,707788800,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_8_254j8 n1065_8_255j8
private theorem n1065_7_127j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨328179617,707788800,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_8_254j10 n1065_8_255j10
private theorem n1065_6_63j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨303847,655360,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_7_126j7 n1065_7_127j7
private theorem n1065_6_63j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨303847,655360,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_7_126j8 n1065_7_127j8
private theorem n1065_6_63j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨303847,655360,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_7_126j10 n1065_7_127j10
private theorem n1065_5_31j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨5126633,11059200,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_6_62j7 n1065_6_63j7
private theorem n1065_5_31j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨5126633,11059200,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_6_62j8 n1065_6_63j8
private theorem n1065_5_31j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨5126633,11059200,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_6_62j10 n1065_6_63j10
private theorem n1065_4_15j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23727,51200,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_5_30j7 n1065_5_31j7
private theorem n1065_4_15j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23727,51200,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_5_30j8 n1065_5_31j8
private theorem n1065_4_15j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23727,51200,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_5_30j10 n1065_5_31j10
private theorem n1065_3_7j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨80027,172800,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_4_14j7 n1065_4_15j7
private theorem n1065_3_7j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨80027,172800,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_4_14j8 n1065_4_15j8
private theorem n1065_3_7j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨80027,172800,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_4_14j10 n1065_4_15j10
private theorem n1065_2_3j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨37,80,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_3_6j7 n1065_3_7j7
private theorem n1065_2_3j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨37,80,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_3_6j8 n1065_3_7j8
private theorem n1065_2_3j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨37,80,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_3_6j10 n1065_3_7j10
private theorem n1065_1_1j6 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨2491,5400,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1065_2_2j6 n1065_2_3j6
private theorem n1065_1_1j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨2491,5400,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_2_2j7 n1065_2_3j7
private theorem n1065_1_1j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨2491,5400,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_2_2j8 n1065_2_3j8
private theorem n1065_1_1j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨2491,5400,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_2_2j10 n1065_2_3j10
private theorem n1065_0_0j5 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1065_1_0j5 n1065_1_1j5
private theorem n1065_0_0j6 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1065_1_0j6 n1065_1_1j6
private theorem n1065_0_0j7 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1065_1_0j7 n1065_1_1j7
private theorem n1065_0_0j8 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1065_1_0j8 n1065_1_1j8
private theorem n1065_0_0j10 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1065_1_0j10 n1065_1_1j10
private theorem n1065_0_0j4 : SpanFeatureComponent (atomOwner ⟨1065,by decide⟩) 92 (⟨23,50,by decide,by decide⟩ : ℚ) (⟨313,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion99.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1065_valid endpointValue1066_valid endpointPass1065_4
theorem atomReplay1065 : Numerics.SpanFeatureBounds (atomOwner ⟨1065,by decide⟩) (atomSpan ⟨1065,by decide⟩) (atomLeft ⟨1065,by decide⟩) (atomRight ⟨1065,by decide⟩) := by
  have hs : atomSpan ⟨1065,by decide⟩ = 92 := by decide +kernel
  have hl : atomLeft ⟨1065,by decide⟩ = (⟨23,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1065,by decide⟩ = (⟨313,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1065_0_0j0
  · exact n1065_0_0j1
  · exact n1065_0_0j2
  · exact n1065_0_0j3
  · exact n1065_0_0j4
  · exact n1065_0_0j5
  · exact n1065_0_0j6
  · exact n1065_0_0j7
  · exact n1065_0_0j8
  · exact n1065_0_0j9
  · exact n1065_0_0j10
private theorem n1066_0_0j0 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨93,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_0_0v (by simp) n1066_0_0t0
private theorem n1066_0_0j1 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨93,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_0_0v (by simp) n1066_0_0t1
private theorem n1066_0_0j2 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨93,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_0_0v (by simp) n1066_0_0t2
private theorem n1066_0_0j3 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨93,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_0_0v (by simp) n1066_0_0t3
private theorem n1066_0_0j9 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨93,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_0_0v (by simp) n1066_0_0t9
private theorem n1066_1_0j6 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨2509,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes92) n1066_1_0v (fun _ => activeSpan92) n1066_1_0t6
private theorem n1066_2_0j5 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨2971,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_2_0v (by simp) n1066_2_0t5
private theorem n1066_8_0j7 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨777980269,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_8_0v (by simp) n1066_8_0t7
private theorem n1066_8_0j8 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨777980269,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_8_0v (by simp) n1066_8_0t8
private theorem n1066_8_0j10 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨777980269,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_8_0v (by simp) n1066_8_0t10
private theorem n1066_8_1j7 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨777980269,1677721600,by decide,by decide⟩ : ℚ) (⟨525146483,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_8_1v (by simp) n1066_8_1t7
private theorem n1066_8_1j8 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨777980269,1677721600,by decide,by decide⟩ : ℚ) (⟨525146483,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_8_1v (by simp) n1066_8_1t8
private theorem n1066_8_1j10 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨777980269,1677721600,by decide,by decide⟩ : ℚ) (⟨525146483,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_8_1v (by simp) n1066_8_1t10
private theorem n1066_7_0j7 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨525146483,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1066_8_0j7 n1066_8_1j7
private theorem n1066_7_0j8 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨525146483,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1066_8_0j8 n1066_8_1j8
private theorem n1066_7_0j10 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨525146483,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1066_8_0j10 n1066_8_1j10
private theorem n1066_7_1j7 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨525146483,1132462080,by decide,by decide⟩ : ℚ) (⟨12156621,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_7_1v (by simp) n1066_7_1t7
private theorem n1066_7_1j8 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨525146483,1132462080,by decide,by decide⟩ : ℚ) (⟨12156621,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_7_1v (by simp) n1066_7_1t8
private theorem n1066_7_1j10 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨525146483,1132462080,by decide,by decide⟩ : ℚ) (⟨12156621,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_7_1v (by simp) n1066_7_1t10
private theorem n1066_6_0j7 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨12156621,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1066_7_0j7 n1066_7_1j7
private theorem n1066_6_0j8 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨12156621,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1066_7_0j8 n1066_7_1j8
private theorem n1066_6_0j10 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨12156621,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1066_7_0j10 n1066_7_1j10
private theorem n1066_6_1j7 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨12156621,26214400,by decide,by decide⟩ : ℚ) (⟨41031631,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_6_1v (by simp) n1066_6_1t7
private theorem n1066_6_1j8 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨12156621,26214400,by decide,by decide⟩ : ℚ) (⟨41031631,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_6_1v (by simp) n1066_6_1t8
private theorem n1066_6_1j10 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨12156621,26214400,by decide,by decide⟩ : ℚ) (⟨41031631,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_6_1v (by simp) n1066_6_1t10
private theorem n1066_5_0j7 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨41031631,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1066_6_0j7 n1066_6_1j7
private theorem n1066_5_0j8 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨41031631,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1066_6_0j8 n1066_6_1j8
private theorem n1066_5_0j10 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨41031631,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1066_6_0j10 n1066_6_1j10
private theorem n1066_5_1j7 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨41031631,88473600,by decide,by decide⟩ : ℚ) (⟨189989,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_5_1v (by simp) n1066_5_1t7
private theorem n1066_5_1j8 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨41031631,88473600,by decide,by decide⟩ : ℚ) (⟨189989,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_5_1v (by simp) n1066_5_1t8
private theorem n1066_5_1j10 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨41031631,88473600,by decide,by decide⟩ : ℚ) (⟨189989,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_5_1v (by simp) n1066_5_1t10
private theorem n1066_4_0j7 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨189989,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1066_5_0j7 n1066_5_1j7
private theorem n1066_4_0j8 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨189989,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1066_5_0j8 n1066_5_1j8
private theorem n1066_4_0j10 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨189989,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1066_5_0j10 n1066_5_1j10
private theorem n1066_4_1j7 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨189989,409600,by decide,by decide⟩ : ℚ) (⟨128279,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_4_1v (by simp) n1066_4_1t7
private theorem n1066_4_1j8 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨189989,409600,by decide,by decide⟩ : ℚ) (⟨128279,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_4_1v (by simp) n1066_4_1t8
private theorem n1066_4_1j10 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨189989,409600,by decide,by decide⟩ : ℚ) (⟨128279,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_4_1v (by simp) n1066_4_1t10
private theorem n1066_3_0j7 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨128279,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1066_4_0j7 n1066_4_1j7
private theorem n1066_3_0j8 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨128279,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1066_4_0j8 n1066_4_1j8
private theorem n1066_3_0j10 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨128279,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1066_4_0j10 n1066_4_1j10
private theorem n1066_3_1j7 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨128279,276480,by decide,by decide⟩ : ℚ) (⟨2971,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_3_1v (by simp) n1066_3_1t7
private theorem n1066_3_1j8 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨128279,276480,by decide,by decide⟩ : ℚ) (⟨2971,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_3_1v (by simp) n1066_3_1t8
private theorem n1066_3_1j10 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨128279,276480,by decide,by decide⟩ : ℚ) (⟨2971,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_3_1v (by simp) n1066_3_1t10
private theorem n1066_2_0j7 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨2971,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1066_3_0j7 n1066_3_1j7
private theorem n1066_2_0j8 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨2971,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1066_3_0j8 n1066_3_1j8
private theorem n1066_2_0j10 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨2971,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1066_3_0j10 n1066_3_1j10
private theorem n1066_2_1j5 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨2971,6400,by decide,by decide⟩ : ℚ) (⟨2509,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_2_1v (by simp) n1066_2_1t5
private theorem n1066_2_1j7 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨2971,6400,by decide,by decide⟩ : ℚ) (⟨2509,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_2_1v (by simp) n1066_2_1t7
private theorem n1066_2_1j8 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨2971,6400,by decide,by decide⟩ : ℚ) (⟨2509,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_2_1v (by simp) n1066_2_1t8
private theorem n1066_2_1j10 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨2971,6400,by decide,by decide⟩ : ℚ) (⟨2509,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_2_1v (by simp) n1066_2_1t10
private theorem n1066_1_0j5 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨2509,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1066_2_0j5 n1066_2_1j5
private theorem n1066_1_0j7 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨2509,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1066_2_0j7 n1066_2_1j7
private theorem n1066_1_0j8 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨2509,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1066_2_0j8 n1066_2_1j8
private theorem n1066_1_0j10 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨2509,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1066_2_0j10 n1066_2_1j10
private theorem n1066_1_1j5 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨2509,5400,by decide,by decide⟩ : ℚ) (⟨93,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_1_1v (by simp) n1066_1_1t5
private theorem n1066_1_1j6 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨2509,5400,by decide,by decide⟩ : ℚ) (⟨93,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes92) n1066_1_1v (fun _ => activeSpan92) n1066_1_1t6
private theorem n1066_1_1j7 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨2509,5400,by decide,by decide⟩ : ℚ) (⟨93,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_1_1v (by simp) n1066_1_1t7
private theorem n1066_1_1j8 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨2509,5400,by decide,by decide⟩ : ℚ) (⟨93,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_1_1v (by simp) n1066_1_1t8
private theorem n1066_1_1j10 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨2509,5400,by decide,by decide⟩ : ℚ) (⟨93,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1066_1_1v (by simp) n1066_1_1t10
private theorem n1066_0_0j5 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨93,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1066_1_0j5 n1066_1_1j5
private theorem n1066_0_0j6 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨93,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1066_1_0j6 n1066_1_1j6
private theorem n1066_0_0j7 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨93,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1066_1_0j7 n1066_1_1j7
private theorem n1066_0_0j8 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨93,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1066_1_0j8 n1066_1_1j8
private theorem n1066_0_0j10 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨93,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1066_1_0j10 n1066_1_1j10
private theorem n1066_0_0j4 : SpanFeatureComponent (atomOwner ⟨1066,by decide⟩) 92 (⟨313,675,by decide,by decide⟩ : ℚ) (⟨93,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion99.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1066_valid endpointValue1067_valid endpointPass1066_4
theorem atomReplay1066 : Numerics.SpanFeatureBounds (atomOwner ⟨1066,by decide⟩) (atomSpan ⟨1066,by decide⟩) (atomLeft ⟨1066,by decide⟩) (atomRight ⟨1066,by decide⟩) := by
  have hs : atomSpan ⟨1066,by decide⟩ = 92 := by decide +kernel
  have hl : atomLeft ⟨1066,by decide⟩ = (⟨313,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1066,by decide⟩ = (⟨93,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1066_0_0j0
  · exact n1066_0_0j1
  · exact n1066_0_0j2
  · exact n1066_0_0j3
  · exact n1066_0_0j4
  · exact n1066_0_0j5
  · exact n1066_0_0j6
  · exact n1066_0_0j7
  · exact n1066_0_0j8
  · exact n1066_0_0j9
  · exact n1066_0_0j10
private theorem n1067_0_0j0 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨93,200,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_0_0v (by simp) n1067_0_0t0
private theorem n1067_0_0j1 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨93,200,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_0_0v (by simp) n1067_0_0t1
private theorem n1067_0_0j2 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨93,200,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_0_0v (by simp) n1067_0_0t2
private theorem n1067_0_0j3 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨93,200,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_0_0v (by simp) n1067_0_0t3
private theorem n1067_0_0j5 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨93,200,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_0_0v (by simp) n1067_0_0t5
private theorem n1067_0_0j6 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨93,200,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes93) n1067_0_0v (fun _ => activeSpan93) n1067_0_0t6
private theorem n1067_0_0j9 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨93,200,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_0_0v (by simp) n1067_0_0t9
private theorem n1067_1_0j7 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨93,200,by decide,by decide⟩ : ℚ) (⟨2513,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_1_0v (by simp) n1067_1_0t7
private theorem n1067_1_0j8 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨93,200,by decide,by decide⟩ : ℚ) (⟨2513,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_1_0v (by simp) n1067_1_0t8
private theorem n1067_1_0j10 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨93,200,by decide,by decide⟩ : ℚ) (⟨2513,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_1_0v (by simp) n1067_1_0t10
private theorem n1067_2_2j7 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨2513,5400,by decide,by decide⟩ : ℚ) (⟨2981,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_2_2v (by simp) n1067_2_2t7
private theorem n1067_2_2j8 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨2513,5400,by decide,by decide⟩ : ℚ) (⟨2981,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_2_2v (by simp) n1067_2_2t8
private theorem n1067_2_2j10 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨2513,5400,by decide,by decide⟩ : ℚ) (⟨2981,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_2_2v (by simp) n1067_2_2t10
private theorem n1067_3_6j7 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨2981,6400,by decide,by decide⟩ : ℚ) (⟨644237,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_3_6v (by simp) n1067_3_6t7
private theorem n1067_3_6j8 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨2981,6400,by decide,by decide⟩ : ℚ) (⟨644237,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_3_6v (by simp) n1067_3_6t8
private theorem n1067_3_6j10 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨2981,6400,by decide,by decide⟩ : ℚ) (⟨644237,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_3_6v (by simp) n1067_3_6t10
private theorem n1067_4_14j7 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨644237,1382400,by decide,by decide⟩ : ℚ) (⟨190939,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_4_14v (by simp) n1067_4_14t7
private theorem n1067_4_14j8 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨644237,1382400,by decide,by decide⟩ : ℚ) (⟨190939,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_4_14v (by simp) n1067_4_14t8
private theorem n1067_4_14j10 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨644237,1382400,by decide,by decide⟩ : ℚ) (⟨190939,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_4_14v (by simp) n1067_4_14t10
private theorem n1067_5_30j7 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨190939,409600,by decide,by decide⟩ : ℚ) (⟨41248817,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_5_30v (by simp) n1067_5_30t7
private theorem n1067_5_30j8 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨190939,409600,by decide,by decide⟩ : ℚ) (⟨41248817,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_5_30v (by simp) n1067_5_30t8
private theorem n1067_5_30j10 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨190939,409600,by decide,by decide⟩ : ℚ) (⟨41248817,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_5_30v (by simp) n1067_5_30t10
private theorem n1067_6_62j7 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨41248817,88473600,by decide,by decide⟩ : ℚ) (⟨12222771,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_6_62v (by simp) n1067_6_62t7
private theorem n1067_6_62j8 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨41248817,88473600,by decide,by decide⟩ : ℚ) (⟨12222771,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_6_62v (by simp) n1067_6_62t8
private theorem n1067_6_62j10 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨41248817,88473600,by decide,by decide⟩ : ℚ) (⟨12222771,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_6_62v (by simp) n1067_6_62t10
private theorem n1067_7_126j7 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨12222771,26214400,by decide,by decide⟩ : ℚ) (⟨2640216257,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_7_126v (by simp) n1067_7_126t7
private theorem n1067_7_126j8 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨12222771,26214400,by decide,by decide⟩ : ℚ) (⟨2640216257,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_7_126v (by simp) n1067_7_126t8
private theorem n1067_7_126j10 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨12222771,26214400,by decide,by decide⟩ : ℚ) (⟨2640216257,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_7_126v (by simp) n1067_7_126t10
private theorem n1067_8_254j7 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨2640216257,5662310400,by decide,by decide⟩ : ℚ) (⟨782300819,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_8_254v (by simp) n1067_8_254t7
private theorem n1067_8_254j8 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨2640216257,5662310400,by decide,by decide⟩ : ℚ) (⟨782300819,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_8_254v (by simp) n1067_8_254t8
private theorem n1067_8_254j10 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨2640216257,5662310400,by decide,by decide⟩ : ℚ) (⟨782300819,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_8_254v (by simp) n1067_8_254t10
private theorem n1067_8_255j7 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨782300819,1677721600,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_8_255v (by simp) n1067_8_255t7
private theorem n1067_8_255j8 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨782300819,1677721600,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_8_255v (by simp) n1067_8_255t8
private theorem n1067_8_255j10 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨782300819,1677721600,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1067_8_255v (by simp) n1067_8_255t10
private theorem n1067_7_127j7 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨2640216257,5662310400,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1067_8_254j7 n1067_8_255j7
private theorem n1067_7_127j8 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨2640216257,5662310400,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1067_8_254j8 n1067_8_255j8
private theorem n1067_7_127j10 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨2640216257,5662310400,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1067_8_254j10 n1067_8_255j10
private theorem n1067_6_63j7 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨12222771,26214400,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1067_7_126j7 n1067_7_127j7
private theorem n1067_6_63j8 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨12222771,26214400,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1067_7_126j8 n1067_7_127j8
private theorem n1067_6_63j10 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨12222771,26214400,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1067_7_126j10 n1067_7_127j10
private theorem n1067_5_31j7 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨41248817,88473600,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1067_6_62j7 n1067_6_63j7
private theorem n1067_5_31j8 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨41248817,88473600,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1067_6_62j8 n1067_6_63j8
private theorem n1067_5_31j10 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨41248817,88473600,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1067_6_62j10 n1067_6_63j10
private theorem n1067_4_15j7 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨190939,409600,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1067_5_30j7 n1067_5_31j7
private theorem n1067_4_15j8 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨190939,409600,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1067_5_30j8 n1067_5_31j8
private theorem n1067_4_15j10 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨190939,409600,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1067_5_30j10 n1067_5_31j10
private theorem n1067_3_7j7 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨644237,1382400,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1067_4_14j7 n1067_4_15j7
private theorem n1067_3_7j8 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨644237,1382400,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1067_4_14j8 n1067_4_15j8
private theorem n1067_3_7j10 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨644237,1382400,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1067_4_14j10 n1067_4_15j10
private theorem n1067_2_3j7 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨2981,6400,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1067_3_6j7 n1067_3_7j7
private theorem n1067_2_3j8 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨2981,6400,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1067_3_6j8 n1067_3_7j8
private theorem n1067_2_3j10 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨2981,6400,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1067_3_6j10 n1067_3_7j10
private theorem n1067_1_1j7 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨2513,5400,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1067_2_2j7 n1067_2_3j7
private theorem n1067_1_1j8 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨2513,5400,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1067_2_2j8 n1067_2_3j8
private theorem n1067_1_1j10 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨2513,5400,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1067_2_2j10 n1067_2_3j10
private theorem n1067_0_0j7 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨93,200,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1067_1_0j7 n1067_1_1j7
private theorem n1067_0_0j8 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨93,200,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1067_1_0j8 n1067_1_1j8
private theorem n1067_0_0j10 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨93,200,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1067_1_0j10 n1067_1_1j10
private theorem n1067_0_0j4 : SpanFeatureComponent (atomOwner ⟨1067,by decide⟩) 93 (⟨93,200,by decide,by decide⟩ : ℚ) (⟨1259,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion100.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1067_valid endpointValue1068_valid endpointPass1067_4
theorem atomReplay1067 : Numerics.SpanFeatureBounds (atomOwner ⟨1067,by decide⟩) (atomSpan ⟨1067,by decide⟩) (atomLeft ⟨1067,by decide⟩) (atomRight ⟨1067,by decide⟩) := by
  have hs : atomSpan ⟨1067,by decide⟩ = 93 := by decide +kernel
  have hl : atomLeft ⟨1067,by decide⟩ = (⟨93,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1067,by decide⟩ = (⟨1259,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1067_0_0j0
  · exact n1067_0_0j1
  · exact n1067_0_0j2
  · exact n1067_0_0j3
  · exact n1067_0_0j4
  · exact n1067_0_0j5
  · exact n1067_0_0j6
  · exact n1067_0_0j7
  · exact n1067_0_0j8
  · exact n1067_0_0j9
  · exact n1067_0_0j10
private theorem n1068_0_0j0 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_0_0v (by simp) n1068_0_0t0
private theorem n1068_0_0j1 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_0_0v (by simp) n1068_0_0t1
private theorem n1068_0_0j2 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_0_0v (by simp) n1068_0_0t2
private theorem n1068_0_0j3 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_0_0v (by simp) n1068_0_0t3
private theorem n1068_0_0j9 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_0_0v (by simp) n1068_0_0t9
private theorem n1068_3_0j5 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨80677,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_3_0v (by simp) n1068_3_0t5
private theorem n1068_3_0j6 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨80677,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes93) n1068_3_0v (fun _ => activeSpan93) n1068_3_0t6
private theorem n1068_9_0j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨21122908543,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_9_0v (by simp) n1068_9_0t7
private theorem n1068_9_0j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨21122908543,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_9_0v (by simp) n1068_9_0t8
private theorem n1068_9_0j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨21122908543,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_9_0v (by simp) n1068_9_0t10
private theorem n1068_9_1j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨21122908543,45298483200,by decide,by decide⟩ : ℚ) (⟨97793069,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_9_1v (by simp) n1068_9_1t7
private theorem n1068_9_1j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨21122908543,45298483200,by decide,by decide⟩ : ℚ) (⟨97793069,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_9_1v (by simp) n1068_9_1t8
private theorem n1068_9_1j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨21122908543,45298483200,by decide,by decide⟩ : ℚ) (⟨97793069,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_9_1v (by simp) n1068_9_1t10
private theorem n1068_8_0j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨97793069,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_9_0j7 n1068_9_1j7
private theorem n1068_8_0j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨97793069,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1068_9_0j8 n1068_9_1j8
private theorem n1068_8_0j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨97793069,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_9_0j10 n1068_9_1j10
private theorem n1068_8_1j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨97793069,209715200,by decide,by decide⟩ : ℚ) (⟨330063967,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_8_1v (by simp) n1068_8_1t7
private theorem n1068_8_1j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨97793069,209715200,by decide,by decide⟩ : ℚ) (⟨330063967,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_8_1v (by simp) n1068_8_1t8
private theorem n1068_8_1j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨97793069,209715200,by decide,by decide⟩ : ℚ) (⟨330063967,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_8_1v (by simp) n1068_8_1t10
private theorem n1068_7_0j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨330063967,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_8_0j7 n1068_8_1j7
private theorem n1068_7_0j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨330063967,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1068_8_0j8 n1068_8_1j8
private theorem n1068_7_0j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨330063967,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_8_0j10 n1068_8_1j10
private theorem n1068_7_1j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨330063967,707788800,by decide,by decide⟩ : ℚ) (⟨1528189,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_7_1v (by simp) n1068_7_1t7
private theorem n1068_7_1j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨330063967,707788800,by decide,by decide⟩ : ℚ) (⟨1528189,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_7_1v (by simp) n1068_7_1t8
private theorem n1068_7_1j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨330063967,707788800,by decide,by decide⟩ : ℚ) (⟨1528189,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_7_1v (by simp) n1068_7_1t10
private theorem n1068_6_0j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨1528189,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_7_0j7 n1068_7_1j7
private theorem n1068_6_0j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨1528189,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1068_7_0j8 n1068_7_1j8
private theorem n1068_6_0j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨1528189,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_7_0j10 n1068_7_1j10
private theorem n1068_6_1j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1528189,3276800,by decide,by decide⟩ : ℚ) (⟨5158423,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_6_1v (by simp) n1068_6_1t7
private theorem n1068_6_1j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1528189,3276800,by decide,by decide⟩ : ℚ) (⟨5158423,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_6_1v (by simp) n1068_6_1t8
private theorem n1068_6_1j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1528189,3276800,by decide,by decide⟩ : ℚ) (⟨5158423,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_6_1v (by simp) n1068_6_1t10
private theorem n1068_5_0j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨5158423,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_6_0j7 n1068_6_1j7
private theorem n1068_5_0j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨5158423,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1068_6_0j8 n1068_6_1j8
private theorem n1068_5_0j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨5158423,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_6_0j10 n1068_6_1j10
private theorem n1068_5_1j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨5158423,11059200,by decide,by decide⟩ : ℚ) (⟨23889,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_5_1v (by simp) n1068_5_1t7
private theorem n1068_5_1j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨5158423,11059200,by decide,by decide⟩ : ℚ) (⟨23889,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_5_1v (by simp) n1068_5_1t8
private theorem n1068_5_1j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨5158423,11059200,by decide,by decide⟩ : ℚ) (⟨23889,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_5_1v (by simp) n1068_5_1t10
private theorem n1068_4_0j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨23889,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_5_0j7 n1068_5_1j7
private theorem n1068_4_0j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨23889,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1068_5_0j8 n1068_5_1j8
private theorem n1068_4_0j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨23889,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_5_0j10 n1068_5_1j10
private theorem n1068_4_1j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨23889,51200,by decide,by decide⟩ : ℚ) (⟨80677,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_4_1v (by simp) n1068_4_1t7
private theorem n1068_4_1j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨23889,51200,by decide,by decide⟩ : ℚ) (⟨80677,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_4_1v (by simp) n1068_4_1t8
private theorem n1068_4_1j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨23889,51200,by decide,by decide⟩ : ℚ) (⟨80677,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_4_1v (by simp) n1068_4_1t10
private theorem n1068_3_0j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨80677,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_4_0j7 n1068_4_1j7
private theorem n1068_3_0j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨80677,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1068_4_0j8 n1068_4_1j8
private theorem n1068_3_0j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨80677,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_4_0j10 n1068_4_1j10
private theorem n1068_3_1j5 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨80677,172800,by decide,by decide⟩ : ℚ) (⟨187,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_3_1v (by simp) n1068_3_1t5
private theorem n1068_3_1j6 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨80677,172800,by decide,by decide⟩ : ℚ) (⟨187,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes93) n1068_3_1v (fun _ => activeSpan93) n1068_3_1t6
private theorem n1068_3_1j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨80677,172800,by decide,by decide⟩ : ℚ) (⟨187,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_3_1v (by simp) n1068_3_1t7
private theorem n1068_3_1j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨80677,172800,by decide,by decide⟩ : ℚ) (⟨187,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_3_1v (by simp) n1068_3_1t8
private theorem n1068_3_1j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨80677,172800,by decide,by decide⟩ : ℚ) (⟨187,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_3_1v (by simp) n1068_3_1t10
private theorem n1068_2_0j5 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨187,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1068_3_0j5 n1068_3_1j5
private theorem n1068_2_0j6 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨187,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1068_3_0j6 n1068_3_1j6
private theorem n1068_2_0j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨187,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_3_0j7 n1068_3_1j7
private theorem n1068_2_0j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨187,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1068_3_0j8 n1068_3_1j8
private theorem n1068_2_0j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨187,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_3_0j10 n1068_3_1j10
private theorem n1068_2_1j5 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨187,400,by decide,by decide⟩ : ℚ) (⟨2531,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_2_1v (by simp) n1068_2_1t5
private theorem n1068_2_1j6 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨187,400,by decide,by decide⟩ : ℚ) (⟨2531,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes93) n1068_2_1v (fun _ => activeSpan93) n1068_2_1t6
private theorem n1068_2_1j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨187,400,by decide,by decide⟩ : ℚ) (⟨2531,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_2_1v (by simp) n1068_2_1t7
private theorem n1068_2_1j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨187,400,by decide,by decide⟩ : ℚ) (⟨2531,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_2_1v (by simp) n1068_2_1t8
private theorem n1068_2_1j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨187,400,by decide,by decide⟩ : ℚ) (⟨2531,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_2_1v (by simp) n1068_2_1t10
private theorem n1068_1_0j5 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨2531,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1068_2_0j5 n1068_2_1j5
private theorem n1068_1_0j6 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨2531,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1068_2_0j6 n1068_2_1j6
private theorem n1068_1_0j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨2531,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_2_0j7 n1068_2_1j7
private theorem n1068_1_0j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨2531,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1068_2_0j8 n1068_2_1j8
private theorem n1068_1_0j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨2531,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_2_0j10 n1068_2_1j10
private theorem n1068_1_1j5 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨2531,5400,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_1_1v (by simp) n1068_1_1t5
private theorem n1068_2_2j6 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨2531,5400,by decide,by decide⟩ : ℚ) (⟨317,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes93) n1068_2_2v (fun _ => activeSpan93) n1068_2_2t6
private theorem n1068_3_4j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨2531,5400,by decide,by decide⟩ : ℚ) (⟨3003,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_3_4v (by simp) n1068_3_4t7
private theorem n1068_3_4j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨2531,5400,by decide,by decide⟩ : ℚ) (⟨3003,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_3_4v (by simp) n1068_3_4t8
private theorem n1068_3_4j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨2531,5400,by decide,by decide⟩ : ℚ) (⟨3003,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_3_4v (by simp) n1068_3_4t10
private theorem n1068_3_5j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨3003,6400,by decide,by decide⟩ : ℚ) (⟨317,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_3_5v (by simp) n1068_3_5t7
private theorem n1068_3_5j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨3003,6400,by decide,by decide⟩ : ℚ) (⟨317,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_3_5v (by simp) n1068_3_5t8
private theorem n1068_3_5j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨3003,6400,by decide,by decide⟩ : ℚ) (⟨317,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_3_5v (by simp) n1068_3_5t10
private theorem n1068_2_2j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨2531,5400,by decide,by decide⟩ : ℚ) (⟨317,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_3_4j7 n1068_3_5j7
private theorem n1068_2_2j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨2531,5400,by decide,by decide⟩ : ℚ) (⟨317,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1068_3_4j8 n1068_3_5j8
private theorem n1068_2_2j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨2531,5400,by decide,by decide⟩ : ℚ) (⟨317,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_3_4j10 n1068_3_5j10
private theorem n1068_2_3j6 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨317,675,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes93) n1068_2_3v (fun _ => activeSpan93) n1068_2_3t6
private theorem n1068_4_12j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨317,675,by decide,by decide⟩ : ℚ) (⟨24053,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_4_12v (by simp) n1068_4_12t7
private theorem n1068_4_12j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨317,675,by decide,by decide⟩ : ℚ) (⟨24053,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_4_12v (by simp) n1068_4_12t8
private theorem n1068_4_12j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨317,675,by decide,by decide⟩ : ℚ) (⟨24053,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_4_12v (by simp) n1068_4_12t10
private theorem n1068_4_13j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨24053,51200,by decide,by decide⟩ : ℚ) (⟨81199,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_4_13v (by simp) n1068_4_13t7
private theorem n1068_4_13j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨24053,51200,by decide,by decide⟩ : ℚ) (⟨81199,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_4_13v (by simp) n1068_4_13t8
private theorem n1068_4_13j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨24053,51200,by decide,by decide⟩ : ℚ) (⟨81199,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_4_13v (by simp) n1068_4_13t10
private theorem n1068_3_6j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨317,675,by decide,by decide⟩ : ℚ) (⟨81199,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_4_12j7 n1068_4_13j7
private theorem n1068_3_6j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨317,675,by decide,by decide⟩ : ℚ) (⟨81199,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1068_4_12j8 n1068_4_13j8
private theorem n1068_3_6j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨317,675,by decide,by decide⟩ : ℚ) (⟨81199,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_4_12j10 n1068_4_13j10
private theorem n1068_5_28j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨81199,172800,by decide,by decide⟩ : ℚ) (⟨192489,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_5_28v (by simp) n1068_5_28t7
private theorem n1068_5_28j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨81199,172800,by decide,by decide⟩ : ℚ) (⟨192489,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_5_28v (by simp) n1068_5_28t8
private theorem n1068_5_28j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨81199,172800,by decide,by decide⟩ : ℚ) (⟨192489,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_5_28v (by simp) n1068_5_28t10
private theorem n1068_5_29j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨192489,409600,by decide,by decide⟩ : ℚ) (⟨649693,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_5_29v (by simp) n1068_5_29t7
private theorem n1068_5_29j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨192489,409600,by decide,by decide⟩ : ℚ) (⟨649693,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_5_29v (by simp) n1068_5_29t8
private theorem n1068_5_29j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨192489,409600,by decide,by decide⟩ : ℚ) (⟨649693,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_5_29v (by simp) n1068_5_29t10
private theorem n1068_4_14j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨81199,172800,by decide,by decide⟩ : ℚ) (⟨649693,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_5_28j7 n1068_5_29j7
private theorem n1068_4_14j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨81199,172800,by decide,by decide⟩ : ℚ) (⟨649693,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1068_5_28j8 n1068_5_29j8
private theorem n1068_4_14j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨81199,172800,by decide,by decide⟩ : ℚ) (⟨649693,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_5_28j10 n1068_5_29j10
private theorem n1068_6_60j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨649693,1382400,by decide,by decide⟩ : ℚ) (⟨1540049,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_6_60v (by simp) n1068_6_60t7
private theorem n1068_6_60j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨649693,1382400,by decide,by decide⟩ : ℚ) (⟨1540049,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_6_60v (by simp) n1068_6_60t8
private theorem n1068_6_60j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨649693,1382400,by decide,by decide⟩ : ℚ) (⟨1540049,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_6_60v (by simp) n1068_6_60t10
private theorem n1068_6_61j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1540049,3276800,by decide,by decide⟩ : ℚ) (⟨5197753,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_6_61v (by simp) n1068_6_61t7
private theorem n1068_6_61j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1540049,3276800,by decide,by decide⟩ : ℚ) (⟨5197753,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_6_61v (by simp) n1068_6_61t8
private theorem n1068_6_61j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1540049,3276800,by decide,by decide⟩ : ℚ) (⟨5197753,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_6_61v (by simp) n1068_6_61t10
private theorem n1068_5_30j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨649693,1382400,by decide,by decide⟩ : ℚ) (⟨5197753,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_6_60j7 n1068_6_61j7
private theorem n1068_5_30j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨649693,1382400,by decide,by decide⟩ : ℚ) (⟨5197753,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1068_6_60j8 n1068_6_61j8
private theorem n1068_5_30j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨649693,1382400,by decide,by decide⟩ : ℚ) (⟨5197753,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_6_60j10 n1068_6_61j10
private theorem n1068_6_62j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨5197753,11059200,by decide,by decide⟩ : ℚ) (⟨41582449,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_6_62v (by simp) n1068_6_62t8
private theorem n1068_7_124j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨5197753,11059200,by decide,by decide⟩ : ℚ) (⟨12320673,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_7_124v (by simp) n1068_7_124t7
private theorem n1068_7_124j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨5197753,11059200,by decide,by decide⟩ : ℚ) (⟨12320673,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_7_124v (by simp) n1068_7_124t10
private theorem n1068_7_125j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨12320673,26214400,by decide,by decide⟩ : ℚ) (⟨41582449,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_7_125v (by simp) n1068_7_125t7
private theorem n1068_7_125j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨12320673,26214400,by decide,by decide⟩ : ℚ) (⟨41582449,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_7_125v (by simp) n1068_7_125t10
private theorem n1068_6_62j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨5197753,11059200,by decide,by decide⟩ : ℚ) (⟨41582449,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_7_124j7 n1068_7_125j7
private theorem n1068_6_62j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨5197753,11059200,by decide,by decide⟩ : ℚ) (⟨41582449,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_7_124j10 n1068_7_125j10
private theorem n1068_6_63j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨41582449,88473600,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_6_63v (by simp) n1068_6_63t8
private theorem n1068_8_252j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨41582449,88473600,by decide,by decide⟩ : ℚ) (⟨98565953,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_8_252v (by simp) n1068_8_252t7
private theorem n1068_8_252j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨41582449,88473600,by decide,by decide⟩ : ℚ) (⟨98565953,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_8_252v (by simp) n1068_8_252t10
private theorem n1068_8_253j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨98565953,209715200,by decide,by decide⟩ : ℚ) (⟨332660449,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_8_253v (by simp) n1068_8_253t7
private theorem n1068_8_253j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨98565953,209715200,by decide,by decide⟩ : ℚ) (⟨332660449,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_8_253v (by simp) n1068_8_253t10
private theorem n1068_7_126j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨41582449,88473600,by decide,by decide⟩ : ℚ) (⟨332660449,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_8_252j7 n1068_8_253j7
private theorem n1068_7_126j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨41582449,88473600,by decide,by decide⟩ : ℚ) (⟨332660449,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_8_252j10 n1068_8_253j10
private theorem n1068_8_254j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨332660449,707788800,by decide,by decide⟩ : ℚ) (⟨2661285313,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_8_254v (by simp) n1068_8_254t7
private theorem n1068_9_508j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨332660449,707788800,by decide,by decide⟩ : ℚ) (⟨788528769,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_9_508v (by simp) n1068_9_508t10
private theorem n1068_9_509j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨788528769,1677721600,by decide,by decide⟩ : ℚ) (⟨2661285313,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_9_509v (by simp) n1068_9_509t10
private theorem n1068_8_254j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨332660449,707788800,by decide,by decide⟩ : ℚ) (⟨2661285313,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_9_508j10 n1068_9_509j10
private theorem n1068_8_255j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨2661285313,5662310400,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_8_255v (by simp) n1068_8_255t7
private theorem n1068_9_510j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨2661285313,5662310400,by decide,by decide⟩ : ℚ) (⟨21290285953,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_9_510v (by simp) n1068_9_510t10
private theorem n1068_9_511j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨21290285953,45298483200,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1068_9_511v (by simp) n1068_9_511t10
private theorem n1068_8_255j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨2661285313,5662310400,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_9_510j10 n1068_9_511j10
private theorem n1068_7_127j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨332660449,707788800,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_8_254j7 n1068_8_255j7
private theorem n1068_7_127j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨332660449,707788800,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_8_254j10 n1068_8_255j10
private theorem n1068_6_63j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨41582449,88473600,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_7_126j7 n1068_7_127j7
private theorem n1068_6_63j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨41582449,88473600,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_7_126j10 n1068_7_127j10
private theorem n1068_5_31j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨5197753,11059200,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_6_62j7 n1068_6_63j7
private theorem n1068_5_31j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨5197753,11059200,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1068_6_62j8 n1068_6_63j8
private theorem n1068_5_31j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨5197753,11059200,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_6_62j10 n1068_6_63j10
private theorem n1068_4_15j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨649693,1382400,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_5_30j7 n1068_5_31j7
private theorem n1068_4_15j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨649693,1382400,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1068_5_30j8 n1068_5_31j8
private theorem n1068_4_15j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨649693,1382400,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_5_30j10 n1068_5_31j10
private theorem n1068_3_7j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨81199,172800,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_4_14j7 n1068_4_15j7
private theorem n1068_3_7j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨81199,172800,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1068_4_14j8 n1068_4_15j8
private theorem n1068_3_7j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨81199,172800,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_4_14j10 n1068_4_15j10
private theorem n1068_2_3j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨317,675,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_3_6j7 n1068_3_7j7
private theorem n1068_2_3j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨317,675,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1068_3_6j8 n1068_3_7j8
private theorem n1068_2_3j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨317,675,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_3_6j10 n1068_3_7j10
private theorem n1068_1_1j6 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨2531,5400,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1068_2_2j6 n1068_2_3j6
private theorem n1068_1_1j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨2531,5400,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_2_2j7 n1068_2_3j7
private theorem n1068_1_1j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨2531,5400,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1068_2_2j8 n1068_2_3j8
private theorem n1068_1_1j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨2531,5400,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_2_2j10 n1068_2_3j10
private theorem n1068_0_0j5 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1068_1_0j5 n1068_1_1j5
private theorem n1068_0_0j6 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1068_1_0j6 n1068_1_1j6
private theorem n1068_0_0j7 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1068_1_0j7 n1068_1_1j7
private theorem n1068_0_0j8 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1068_1_0j8 n1068_1_1j8
private theorem n1068_0_0j10 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1068_1_0j10 n1068_1_1j10
private theorem n1068_0_0j4 : SpanFeatureComponent (atomOwner ⟨1068,by decide⟩) 93 (⟨1259,2700,by decide,by decide⟩ : ℚ) (⟨47,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion100.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1068_valid endpointValue1069_valid endpointPass1068_4
theorem atomReplay1068 : Numerics.SpanFeatureBounds (atomOwner ⟨1068,by decide⟩) (atomSpan ⟨1068,by decide⟩) (atomLeft ⟨1068,by decide⟩) (atomRight ⟨1068,by decide⟩) := by
  have hs : atomSpan ⟨1068,by decide⟩ = 93 := by decide +kernel
  have hl : atomLeft ⟨1068,by decide⟩ = (⟨1259,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1068,by decide⟩ = (⟨47,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1068_0_0j0
  · exact n1068_0_0j1
  · exact n1068_0_0j2
  · exact n1068_0_0j3
  · exact n1068_0_0j4
  · exact n1068_0_0j5
  · exact n1068_0_0j6
  · exact n1068_0_0j7
  · exact n1068_0_0j8
  · exact n1068_0_0j9
  · exact n1068_0_0j10
private theorem n1069_0_0j0 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_0_0v (by simp) n1069_0_0t0
private theorem n1069_0_0j1 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_0_0v (by simp) n1069_0_0t1
private theorem n1069_0_0j2 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_0_0v (by simp) n1069_0_0t2
private theorem n1069_0_0j3 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_0_0v (by simp) n1069_0_0t3
private theorem n1069_0_0j9 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_0_0v (by simp) n1069_0_0t9
private theorem n1069_2_0j5 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨81233,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_2_0v (by simp) n1069_2_0t5
private theorem n1069_2_0j6 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨81233,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes94) n1069_2_0v (fun _ => activeSpan94) n1069_2_0t6
private theorem n1069_5_0j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨8316547,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_5_0v (by simp) n1069_5_0t8
private theorem n1069_7_0j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨2661286463,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_7_0v (by simp) n1069_7_0t7
private theorem n1069_7_0j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨2661286463,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_7_0v (by simp) n1069_7_0t10
private theorem n1069_7_1j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨2661286463,5662310400,by decide,by decide⟩ : ℚ) (⟨332661023,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_7_1v (by simp) n1069_7_1t7
private theorem n1069_7_1j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨2661286463,5662310400,by decide,by decide⟩ : ℚ) (⟨332661023,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_7_1v (by simp) n1069_7_1t10
private theorem n1069_6_0j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨332661023,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1069_7_0j7 n1069_7_1j7
private theorem n1069_6_0j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨332661023,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1069_7_0j10 n1069_7_1j10
private theorem n1069_7_2j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨332661023,707788800,by decide,by decide⟩ : ℚ) (⟨19713267,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_7_2v (by simp) n1069_7_2t7
private theorem n1069_7_2j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨332661023,707788800,by decide,by decide⟩ : ℚ) (⟨19713267,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_7_2v (by simp) n1069_7_2t10
private theorem n1069_7_3j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨19713267,41943040,by decide,by decide⟩ : ℚ) (⟨8316547,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_7_3v (by simp) n1069_7_3t7
private theorem n1069_7_3j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨19713267,41943040,by decide,by decide⟩ : ℚ) (⟨8316547,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_7_3v (by simp) n1069_7_3t10
private theorem n1069_6_1j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨332661023,707788800,by decide,by decide⟩ : ℚ) (⟨8316547,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1069_7_2j7 n1069_7_3j7
private theorem n1069_6_1j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨332661023,707788800,by decide,by decide⟩ : ℚ) (⟨8316547,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1069_7_2j10 n1069_7_3j10
private theorem n1069_5_0j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨8316547,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1069_6_0j7 n1069_6_1j7
private theorem n1069_5_0j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨8316547,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1069_6_0j10 n1069_6_1j10
private theorem n1069_6_2j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨8316547,17694720,by decide,by decide⟩ : ℚ) (⟨12320863,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_6_2v (by simp) n1069_6_2t7
private theorem n1069_6_2j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨8316547,17694720,by decide,by decide⟩ : ℚ) (⟨12320863,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_6_2v (by simp) n1069_6_2t8
private theorem n1069_6_2j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨8316547,17694720,by decide,by decide⟩ : ℚ) (⟨12320863,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_6_2v (by simp) n1069_6_2t10
private theorem n1069_6_3j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨12320863,26214400,by decide,by decide⟩ : ℚ) (⟨1039579,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_6_3v (by simp) n1069_6_3t7
private theorem n1069_6_3j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨12320863,26214400,by decide,by decide⟩ : ℚ) (⟨1039579,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_6_3v (by simp) n1069_6_3t8
private theorem n1069_6_3j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨12320863,26214400,by decide,by decide⟩ : ℚ) (⟨1039579,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_6_3v (by simp) n1069_6_3t10
private theorem n1069_5_1j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨8316547,17694720,by decide,by decide⟩ : ℚ) (⟨1039579,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1069_6_2j7 n1069_6_3j7
private theorem n1069_5_1j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨8316547,17694720,by decide,by decide⟩ : ℚ) (⟨1039579,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1069_6_2j8 n1069_6_3j8
private theorem n1069_5_1j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨8316547,17694720,by decide,by decide⟩ : ℚ) (⟨1039579,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1069_6_2j10 n1069_6_3j10
private theorem n1069_4_0j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨1039579,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1069_5_0j7 n1069_5_1j7
private theorem n1069_4_0j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨1039579,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1069_5_0j8 n1069_5_1j8
private theorem n1069_4_0j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨1039579,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1069_5_0j10 n1069_5_1j10
private theorem n1069_5_2j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨1039579,2211840,by decide,by decide⟩ : ℚ) (⟨1540143,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_5_2v (by simp) n1069_5_2t7
private theorem n1069_5_2j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨1039579,2211840,by decide,by decide⟩ : ℚ) (⟨1540143,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_5_2v (by simp) n1069_5_2t8
private theorem n1069_5_2j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨1039579,2211840,by decide,by decide⟩ : ℚ) (⟨1540143,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_5_2v (by simp) n1069_5_2t10
private theorem n1069_5_3j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨1540143,3276800,by decide,by decide⟩ : ℚ) (⟨649763,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_5_3v (by simp) n1069_5_3t7
private theorem n1069_5_3j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨1540143,3276800,by decide,by decide⟩ : ℚ) (⟨649763,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_5_3v (by simp) n1069_5_3t8
private theorem n1069_5_3j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨1540143,3276800,by decide,by decide⟩ : ℚ) (⟨649763,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_5_3v (by simp) n1069_5_3t10
private theorem n1069_4_1j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨1039579,2211840,by decide,by decide⟩ : ℚ) (⟨649763,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1069_5_2j7 n1069_5_3j7
private theorem n1069_4_1j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨1039579,2211840,by decide,by decide⟩ : ℚ) (⟨649763,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1069_5_2j8 n1069_5_3j8
private theorem n1069_4_1j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨1039579,2211840,by decide,by decide⟩ : ℚ) (⟨649763,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1069_5_2j10 n1069_5_3j10
private theorem n1069_3_0j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨649763,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1069_4_0j7 n1069_4_1j7
private theorem n1069_3_0j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨649763,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1069_4_0j8 n1069_4_1j8
private theorem n1069_3_0j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨649763,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1069_4_0j10 n1069_4_1j10
private theorem n1069_4_2j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨649763,1382400,by decide,by decide⟩ : ℚ) (⟨38507,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_4_2v (by simp) n1069_4_2t7
private theorem n1069_4_2j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨649763,1382400,by decide,by decide⟩ : ℚ) (⟨38507,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_4_2v (by simp) n1069_4_2t8
private theorem n1069_4_2j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨649763,1382400,by decide,by decide⟩ : ℚ) (⟨38507,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_4_2v (by simp) n1069_4_2t10
private theorem n1069_4_3j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨38507,81920,by decide,by decide⟩ : ℚ) (⟨81233,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_4_3v (by simp) n1069_4_3t7
private theorem n1069_4_3j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨38507,81920,by decide,by decide⟩ : ℚ) (⟨81233,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_4_3v (by simp) n1069_4_3t8
private theorem n1069_4_3j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨38507,81920,by decide,by decide⟩ : ℚ) (⟨81233,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_4_3v (by simp) n1069_4_3t10
private theorem n1069_3_1j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨649763,1382400,by decide,by decide⟩ : ℚ) (⟨81233,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1069_4_2j7 n1069_4_3j7
private theorem n1069_3_1j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨649763,1382400,by decide,by decide⟩ : ℚ) (⟨81233,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1069_4_2j8 n1069_4_3j8
private theorem n1069_3_1j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨649763,1382400,by decide,by decide⟩ : ℚ) (⟨81233,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1069_4_2j10 n1069_4_3j10
private theorem n1069_2_0j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨81233,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1069_3_0j7 n1069_3_1j7
private theorem n1069_2_0j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨81233,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1069_3_0j8 n1069_3_1j8
private theorem n1069_2_0j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨81233,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1069_3_0j10 n1069_3_1j10
private theorem n1069_2_1j5 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨81233,172800,by decide,by decide⟩ : ℚ) (⟨127,270,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_2_1v (by simp) n1069_2_1t5
private theorem n1069_2_1j6 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨81233,172800,by decide,by decide⟩ : ℚ) (⟨127,270,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes94) n1069_2_1v (fun _ => activeSpan94) n1069_2_1t6
private theorem n1069_3_2j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨81233,172800,by decide,by decide⟩ : ℚ) (⟨963,2048,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_3_2v (by simp) n1069_3_2t7
private theorem n1069_3_2j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨81233,172800,by decide,by decide⟩ : ℚ) (⟨963,2048,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_3_2v (by simp) n1069_3_2t8
private theorem n1069_3_2j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨81233,172800,by decide,by decide⟩ : ℚ) (⟨963,2048,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_3_2v (by simp) n1069_3_2t10
private theorem n1069_3_3j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨963,2048,by decide,by decide⟩ : ℚ) (⟨127,270,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_3_3v (by simp) n1069_3_3t7
private theorem n1069_3_3j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨963,2048,by decide,by decide⟩ : ℚ) (⟨127,270,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_3_3v (by simp) n1069_3_3t8
private theorem n1069_3_3j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨963,2048,by decide,by decide⟩ : ℚ) (⟨127,270,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_3_3v (by simp) n1069_3_3t10
private theorem n1069_2_1j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨81233,172800,by decide,by decide⟩ : ℚ) (⟨127,270,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1069_3_2j7 n1069_3_3j7
private theorem n1069_2_1j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨81233,172800,by decide,by decide⟩ : ℚ) (⟨127,270,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1069_3_2j8 n1069_3_3j8
private theorem n1069_2_1j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨81233,172800,by decide,by decide⟩ : ℚ) (⟨127,270,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1069_3_2j10 n1069_3_3j10
private theorem n1069_1_0j5 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨127,270,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1069_2_0j5 n1069_2_1j5
private theorem n1069_1_0j6 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨127,270,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1069_2_0j6 n1069_2_1j6
private theorem n1069_1_0j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨127,270,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1069_2_0j7 n1069_2_1j7
private theorem n1069_1_0j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨127,270,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1069_2_0j8 n1069_2_1j8
private theorem n1069_1_0j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨127,270,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1069_2_0j10 n1069_2_1j10
private theorem n1069_1_1j5 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨127,270,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_1_1v (by simp) n1069_1_1t5
private theorem n1069_1_1j6 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨127,270,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes94) n1069_1_1v (fun _ => activeSpan94) n1069_1_1t6
private theorem n1069_2_2j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨127,270,by decide,by decide⟩ : ℚ) (⟨3013,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_2_2v (by simp) n1069_2_2t7
private theorem n1069_2_2j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨127,270,by decide,by decide⟩ : ℚ) (⟨3013,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_2_2v (by simp) n1069_2_2t8
private theorem n1069_2_2j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨127,270,by decide,by decide⟩ : ℚ) (⟨3013,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_2_2v (by simp) n1069_2_2t10
private theorem n1069_3_6j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨3013,6400,by decide,by decide⟩ : ℚ) (⟨651149,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_3_6v (by simp) n1069_3_6t7
private theorem n1069_3_6j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨3013,6400,by decide,by decide⟩ : ℚ) (⟨651149,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_3_6v (by simp) n1069_3_6t8
private theorem n1069_3_6j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨3013,6400,by decide,by decide⟩ : ℚ) (⟨651149,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_3_6v (by simp) n1069_3_6t10
private theorem n1069_4_14j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨651149,1382400,by decide,by decide⟩ : ℚ) (⟨192987,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_4_14v (by simp) n1069_4_14t7
private theorem n1069_4_14j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨651149,1382400,by decide,by decide⟩ : ℚ) (⟨192987,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_4_14v (by simp) n1069_4_14t8
private theorem n1069_4_14j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨651149,1382400,by decide,by decide⟩ : ℚ) (⟨192987,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_4_14v (by simp) n1069_4_14t10
private theorem n1069_5_30j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨192987,409600,by decide,by decide⟩ : ℚ) (⟨8338237,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_5_30v (by simp) n1069_5_30t7
private theorem n1069_5_30j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨192987,409600,by decide,by decide⟩ : ℚ) (⟨8338237,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_5_30v (by simp) n1069_5_30t8
private theorem n1069_5_30j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨192987,409600,by decide,by decide⟩ : ℚ) (⟨8338237,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_5_30v (by simp) n1069_5_30t10
private theorem n1069_6_62j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨8338237,17694720,by decide,by decide⟩ : ℚ) (⟨12353843,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_6_62v (by simp) n1069_6_62t7
private theorem n1069_6_62j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨8338237,17694720,by decide,by decide⟩ : ℚ) (⟨12353843,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_6_62v (by simp) n1069_6_62t8
private theorem n1069_6_62j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨8338237,17694720,by decide,by decide⟩ : ℚ) (⟨12353843,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_6_62v (by simp) n1069_6_62t10
private theorem n1069_7_126j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨12353843,26214400,by decide,by decide⟩ : ℚ) (⟨2668527809,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_7_126v (by simp) n1069_7_126t7
private theorem n1069_7_126j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨12353843,26214400,by decide,by decide⟩ : ℚ) (⟨2668527809,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_7_126v (by simp) n1069_7_126t8
private theorem n1069_7_126j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨12353843,26214400,by decide,by decide⟩ : ℚ) (⟨2668527809,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_7_126v (by simp) n1069_7_126t10
private theorem n1069_8_254j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨2668527809,5662310400,by decide,by decide⟩ : ℚ) (⟨790689427,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_8_254v (by simp) n1069_8_254t7
private theorem n1069_8_254j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨2668527809,5662310400,by decide,by decide⟩ : ℚ) (⟨790689427,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_8_254v (by simp) n1069_8_254t8
private theorem n1069_8_254j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨2668527809,5662310400,by decide,by decide⟩ : ℚ) (⟨790689427,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_8_254v (by simp) n1069_8_254t10
private theorem n1069_8_255j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨790689427,1677721600,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_8_255v (by simp) n1069_8_255t7
private theorem n1069_8_255j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨790689427,1677721600,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_8_255v (by simp) n1069_8_255t8
private theorem n1069_8_255j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨790689427,1677721600,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1069_8_255v (by simp) n1069_8_255t10
private theorem n1069_7_127j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨2668527809,5662310400,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1069_8_254j7 n1069_8_255j7
private theorem n1069_7_127j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨2668527809,5662310400,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1069_8_254j8 n1069_8_255j8
private theorem n1069_7_127j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨2668527809,5662310400,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1069_8_254j10 n1069_8_255j10
private theorem n1069_6_63j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨12353843,26214400,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1069_7_126j7 n1069_7_127j7
private theorem n1069_6_63j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨12353843,26214400,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1069_7_126j8 n1069_7_127j8
private theorem n1069_6_63j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨12353843,26214400,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1069_7_126j10 n1069_7_127j10
private theorem n1069_5_31j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨8338237,17694720,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1069_6_62j7 n1069_6_63j7
private theorem n1069_5_31j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨8338237,17694720,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1069_6_62j8 n1069_6_63j8
private theorem n1069_5_31j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨8338237,17694720,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1069_6_62j10 n1069_6_63j10
private theorem n1069_4_15j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨192987,409600,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1069_5_30j7 n1069_5_31j7
private theorem n1069_4_15j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨192987,409600,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1069_5_30j8 n1069_5_31j8
private theorem n1069_4_15j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨192987,409600,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1069_5_30j10 n1069_5_31j10
private theorem n1069_3_7j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨651149,1382400,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1069_4_14j7 n1069_4_15j7
private theorem n1069_3_7j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨651149,1382400,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1069_4_14j8 n1069_4_15j8
private theorem n1069_3_7j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨651149,1382400,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1069_4_14j10 n1069_4_15j10
private theorem n1069_2_3j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨3013,6400,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1069_3_6j7 n1069_3_7j7
private theorem n1069_2_3j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨3013,6400,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1069_3_6j8 n1069_3_7j8
private theorem n1069_2_3j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨3013,6400,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1069_3_6j10 n1069_3_7j10
private theorem n1069_1_1j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨127,270,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1069_2_2j7 n1069_2_3j7
private theorem n1069_1_1j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨127,270,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1069_2_2j8 n1069_2_3j8
private theorem n1069_1_1j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨127,270,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1069_2_2j10 n1069_2_3j10
private theorem n1069_0_0j5 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1069_1_0j5 n1069_1_1j5
private theorem n1069_0_0j6 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1069_1_0j6 n1069_1_1j6
private theorem n1069_0_0j7 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1069_1_0j7 n1069_1_1j7
private theorem n1069_0_0j8 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1069_1_0j8 n1069_1_1j8
private theorem n1069_0_0j10 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1069_1_0j10 n1069_1_1j10
private theorem n1069_0_0j4 : SpanFeatureComponent (atomOwner ⟨1069,by decide⟩) 94 (⟨47,100,by decide,by decide⟩ : ℚ) (⟨509,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion101.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1069_valid endpointValue1070_valid endpointPass1069_4
theorem atomReplay1069 : Numerics.SpanFeatureBounds (atomOwner ⟨1069,by decide⟩) (atomSpan ⟨1069,by decide⟩) (atomLeft ⟨1069,by decide⟩) (atomRight ⟨1069,by decide⟩) := by
  have hs : atomSpan ⟨1069,by decide⟩ = 94 := by decide +kernel
  have hl : atomLeft ⟨1069,by decide⟩ = (⟨47,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1069,by decide⟩ = (⟨509,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1069_0_0j0
  · exact n1069_0_0j1
  · exact n1069_0_0j2
  · exact n1069_0_0j3
  · exact n1069_0_0j4
  · exact n1069_0_0j5
  · exact n1069_0_0j6
  · exact n1069_0_0j7
  · exact n1069_0_0j8
  · exact n1069_0_0j9
  · exact n1069_0_0j10
private theorem n1070_0_0j0 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_0_0v (by simp) n1070_0_0t0
private theorem n1070_0_0j1 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_0_0v (by simp) n1070_0_0t1
private theorem n1070_0_0j2 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_0_0v (by simp) n1070_0_0t2
private theorem n1070_0_0j3 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_0_0v (by simp) n1070_0_0t3
private theorem n1070_0_0j9 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_0_0v (by simp) n1070_0_0t9
private theorem n1070_2_0j5 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨81541,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_2_0v (by simp) n1070_2_0t5
private theorem n1070_2_0j6 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨81541,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes94) n1070_2_0v (fun _ => activeSpan94) n1070_2_0t6
private theorem n1070_8_0j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨21349400959,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_8_0v (by simp) n1070_8_0t7
private theorem n1070_8_0j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨21349400959,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_8_0v (by simp) n1070_8_0t8
private theorem n1070_8_0j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨21349400959,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_8_0v (by simp) n1070_8_0t10
private theorem n1070_8_1j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨21349400959,45298483200,by decide,by decide⟩ : ℚ) (⟨19768329,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_8_1v (by simp) n1070_8_1t7
private theorem n1070_8_1j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨21349400959,45298483200,by decide,by decide⟩ : ℚ) (⟨19768329,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_8_1v (by simp) n1070_8_1t8
private theorem n1070_8_1j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨21349400959,45298483200,by decide,by decide⟩ : ℚ) (⟨19768329,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_8_1v (by simp) n1070_8_1t10
private theorem n1070_7_0j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨19768329,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1070_8_0j7 n1070_8_1j7
private theorem n1070_7_0j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨19768329,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1070_8_0j8 n1070_8_1j8
private theorem n1070_7_0j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨19768329,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1070_8_0j10 n1070_8_1j10
private theorem n1070_7_1j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨19768329,41943040,by decide,by decide⟩ : ℚ) (⟨333602911,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_7_1v (by simp) n1070_7_1t7
private theorem n1070_7_1j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨19768329,41943040,by decide,by decide⟩ : ℚ) (⟨333602911,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_7_1v (by simp) n1070_7_1t8
private theorem n1070_7_1j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨19768329,41943040,by decide,by decide⟩ : ℚ) (⟨333602911,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_7_1v (by simp) n1070_7_1t10
private theorem n1070_6_0j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨333602911,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1070_7_0j7 n1070_7_1j7
private theorem n1070_6_0j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨333602911,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1070_7_0j8 n1070_7_1j8
private theorem n1070_6_0j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨333602911,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1070_7_0j10 n1070_7_1j10
private theorem n1070_6_1j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨333602911,707788800,by decide,by decide⟩ : ℚ) (⟨1544573,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_6_1v (by simp) n1070_6_1t7
private theorem n1070_6_1j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨333602911,707788800,by decide,by decide⟩ : ℚ) (⟨1544573,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_6_1v (by simp) n1070_6_1t8
private theorem n1070_6_1j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨333602911,707788800,by decide,by decide⟩ : ℚ) (⟨1544573,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_6_1v (by simp) n1070_6_1t10
private theorem n1070_5_0j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨1544573,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1070_6_0j7 n1070_6_1j7
private theorem n1070_5_0j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨1544573,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1070_6_0j8 n1070_6_1j8
private theorem n1070_5_0j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨1544573,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1070_6_0j10 n1070_6_1j10
private theorem n1070_5_1j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨1544573,3276800,by decide,by decide⟩ : ℚ) (⟨5213719,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_5_1v (by simp) n1070_5_1t7
private theorem n1070_5_1j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨1544573,3276800,by decide,by decide⟩ : ℚ) (⟨5213719,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_5_1v (by simp) n1070_5_1t8
private theorem n1070_5_1j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨1544573,3276800,by decide,by decide⟩ : ℚ) (⟨5213719,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_5_1v (by simp) n1070_5_1t10
private theorem n1070_4_0j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨5213719,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1070_5_0j7 n1070_5_1j7
private theorem n1070_4_0j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨5213719,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1070_5_0j8 n1070_5_1j8
private theorem n1070_4_0j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨5213719,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1070_5_0j10 n1070_5_1j10
private theorem n1070_4_1j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨5213719,11059200,by decide,by decide⟩ : ℚ) (⟨4829,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_4_1v (by simp) n1070_4_1t7
private theorem n1070_4_1j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨5213719,11059200,by decide,by decide⟩ : ℚ) (⟨4829,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_4_1v (by simp) n1070_4_1t8
private theorem n1070_4_1j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨5213719,11059200,by decide,by decide⟩ : ℚ) (⟨4829,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_4_1v (by simp) n1070_4_1t10
private theorem n1070_3_0j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨4829,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1070_4_0j7 n1070_4_1j7
private theorem n1070_3_0j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨4829,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1070_4_0j8 n1070_4_1j8
private theorem n1070_3_0j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨4829,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1070_4_0j10 n1070_4_1j10
private theorem n1070_3_1j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨4829,10240,by decide,by decide⟩ : ℚ) (⟨81541,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_3_1v (by simp) n1070_3_1t7
private theorem n1070_3_1j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨4829,10240,by decide,by decide⟩ : ℚ) (⟨81541,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_3_1v (by simp) n1070_3_1t8
private theorem n1070_3_1j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨4829,10240,by decide,by decide⟩ : ℚ) (⟨81541,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_3_1v (by simp) n1070_3_1t10
private theorem n1070_2_0j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨81541,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1070_3_0j7 n1070_3_1j7
private theorem n1070_2_0j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨81541,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1070_3_0j8 n1070_3_1j8
private theorem n1070_2_0j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨81541,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1070_3_0j10 n1070_3_1j10
private theorem n1070_2_1j5 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨81541,172800,by decide,by decide⟩ : ℚ) (⟨189,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_2_1v (by simp) n1070_2_1t5
private theorem n1070_2_1j6 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨81541,172800,by decide,by decide⟩ : ℚ) (⟨189,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes94) n1070_2_1v (fun _ => activeSpan94) n1070_2_1t6
private theorem n1070_2_1j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨81541,172800,by decide,by decide⟩ : ℚ) (⟨189,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_2_1v (by simp) n1070_2_1t7
private theorem n1070_2_1j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨81541,172800,by decide,by decide⟩ : ℚ) (⟨189,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_2_1v (by simp) n1070_2_1t8
private theorem n1070_2_1j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨81541,172800,by decide,by decide⟩ : ℚ) (⟨189,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_2_1v (by simp) n1070_2_1t10
private theorem n1070_1_0j5 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨189,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1070_2_0j5 n1070_2_1j5
private theorem n1070_1_0j6 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨189,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1070_2_0j6 n1070_2_1j6
private theorem n1070_1_0j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨189,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1070_2_0j7 n1070_2_1j7
private theorem n1070_1_0j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨189,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1070_2_0j8 n1070_2_1j8
private theorem n1070_1_0j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨189,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1070_2_0j10 n1070_2_1j10
private theorem n1070_1_1j5 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨189,400,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_1_1v (by simp) n1070_1_1t5
private theorem n1070_1_1j6 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨189,400,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes94) n1070_1_1v (fun _ => activeSpan94) n1070_1_1t6
private theorem n1070_2_2j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨189,400,by decide,by decide⟩ : ℚ) (⟨16351,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_2_2v (by simp) n1070_2_2t7
private theorem n1070_2_2j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨189,400,by decide,by decide⟩ : ℚ) (⟨16351,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_2_2v (by simp) n1070_2_2t8
private theorem n1070_2_2j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨189,400,by decide,by decide⟩ : ℚ) (⟨16351,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_2_2v (by simp) n1070_2_2t10
private theorem n1070_3_6j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨16351,34560,by decide,by decide⟩ : ℚ) (⟨24239,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_3_6v (by simp) n1070_3_6t7
private theorem n1070_3_6j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨16351,34560,by decide,by decide⟩ : ℚ) (⟨24239,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_3_6v (by simp) n1070_3_6t8
private theorem n1070_3_6j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨16351,34560,by decide,by decide⟩ : ℚ) (⟨24239,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_3_6v (by simp) n1070_3_6t10
private theorem n1070_4_14j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨24239,51200,by decide,by decide⟩ : ℚ) (⟨209489,442368,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_4_14v (by simp) n1070_4_14t7
private theorem n1070_4_14j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨24239,51200,by decide,by decide⟩ : ℚ) (⟨209489,442368,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_4_14v (by simp) n1070_4_14t8
private theorem n1070_4_14j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨24239,51200,by decide,by decide⟩ : ℚ) (⟨209489,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_4_14v (by simp) n1070_4_14t10
private theorem n1070_5_30j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨209489,442368,by decide,by decide⟩ : ℚ) (⟨1552003,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_5_30v (by simp) n1070_5_30t7
private theorem n1070_5_30j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨209489,442368,by decide,by decide⟩ : ℚ) (⟨1552003,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_5_30v (by simp) n1070_5_30t8
private theorem n1070_5_30j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨209489,442368,by decide,by decide⟩ : ℚ) (⟨1552003,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_5_30v (by simp) n1070_5_30t10
private theorem n1070_6_62j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨1552003,3276800,by decide,by decide⟩ : ℚ) (⟨67051501,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_6_62v (by simp) n1070_6_62t7
private theorem n1070_6_62j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨1552003,3276800,by decide,by decide⟩ : ℚ) (⟨67051501,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_6_62v (by simp) n1070_6_62t8
private theorem n1070_6_62j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨1552003,3276800,by decide,by decide⟩ : ℚ) (⟨67051501,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_6_62v (by simp) n1070_6_62t10
private theorem n1070_7_126j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨67051501,141557760,by decide,by decide⟩ : ℚ) (⟨99339219,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_7_126v (by simp) n1070_7_126t7
private theorem n1070_7_126j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨67051501,141557760,by decide,by decide⟩ : ℚ) (⟨99339219,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_7_126v (by simp) n1070_7_126t8
private theorem n1070_7_126j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨67051501,141557760,by decide,by decide⟩ : ℚ) (⟨99339219,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_7_126v (by simp) n1070_7_126t10
private theorem n1070_8_254j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨99339219,209715200,by decide,by decide⟩ : ℚ) (⟨4291533133,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_8_254v (by simp) n1070_8_254t7
private theorem n1070_8_254j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨99339219,209715200,by decide,by decide⟩ : ℚ) (⟨4291533133,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_8_254v (by simp) n1070_8_254t8
private theorem n1070_8_254j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨99339219,209715200,by decide,by decide⟩ : ℚ) (⟨4291533133,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_8_254v (by simp) n1070_8_254t10
private theorem n1070_8_255j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨4291533133,9059696640,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_8_255v (by simp) n1070_8_255t7
private theorem n1070_8_255j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨4291533133,9059696640,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_8_255v (by simp) n1070_8_255t8
private theorem n1070_8_255j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨4291533133,9059696640,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1070_8_255v (by simp) n1070_8_255t10
private theorem n1070_7_127j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨99339219,209715200,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1070_8_254j7 n1070_8_255j7
private theorem n1070_7_127j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨99339219,209715200,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1070_8_254j8 n1070_8_255j8
private theorem n1070_7_127j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨99339219,209715200,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1070_8_254j10 n1070_8_255j10
private theorem n1070_6_63j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨67051501,141557760,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1070_7_126j7 n1070_7_127j7
private theorem n1070_6_63j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨67051501,141557760,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1070_7_126j8 n1070_7_127j8
private theorem n1070_6_63j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨67051501,141557760,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1070_7_126j10 n1070_7_127j10
private theorem n1070_5_31j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨1552003,3276800,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1070_6_62j7 n1070_6_63j7
private theorem n1070_5_31j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨1552003,3276800,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1070_6_62j8 n1070_6_63j8
private theorem n1070_5_31j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨1552003,3276800,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1070_6_62j10 n1070_6_63j10
private theorem n1070_4_15j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨209489,442368,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1070_5_30j7 n1070_5_31j7
private theorem n1070_4_15j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨209489,442368,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1070_5_30j8 n1070_5_31j8
private theorem n1070_4_15j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨209489,442368,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1070_5_30j10 n1070_5_31j10
private theorem n1070_3_7j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨24239,51200,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1070_4_14j7 n1070_4_15j7
private theorem n1070_3_7j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨24239,51200,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1070_4_14j8 n1070_4_15j8
private theorem n1070_3_7j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨24239,51200,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1070_4_14j10 n1070_4_15j10
private theorem n1070_2_3j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨16351,34560,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1070_3_6j7 n1070_3_7j7
private theorem n1070_2_3j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨16351,34560,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1070_3_6j8 n1070_3_7j8
private theorem n1070_2_3j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨16351,34560,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1070_3_6j10 n1070_3_7j10
private theorem n1070_1_1j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨189,400,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1070_2_2j7 n1070_2_3j7
private theorem n1070_1_1j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨189,400,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1070_2_2j8 n1070_2_3j8
private theorem n1070_1_1j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨189,400,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1070_2_2j10 n1070_2_3j10
private theorem n1070_0_0j5 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1070_1_0j5 n1070_1_1j5
private theorem n1070_0_0j6 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1070_1_0j6 n1070_1_1j6
private theorem n1070_0_0j7 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1070_1_0j7 n1070_1_1j7
private theorem n1070_0_0j8 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1070_1_0j8 n1070_1_1j8
private theorem n1070_0_0j10 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1070_1_0j10 n1070_1_1j10
private theorem n1070_0_0j4 : SpanFeatureComponent (atomOwner ⟨1070,by decide⟩) 94 (⟨509,1080,by decide,by decide⟩ : ℚ) (⟨1279,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion101.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1070_valid endpointValue1071_valid endpointPass1070_4
theorem atomReplay1070 : Numerics.SpanFeatureBounds (atomOwner ⟨1070,by decide⟩) (atomSpan ⟨1070,by decide⟩) (atomLeft ⟨1070,by decide⟩) (atomRight ⟨1070,by decide⟩) := by
  have hs : atomSpan ⟨1070,by decide⟩ = 94 := by decide +kernel
  have hl : atomLeft ⟨1070,by decide⟩ = (⟨509,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1070,by decide⟩ = (⟨1279,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1070_0_0j0
  · exact n1070_0_0j1
  · exact n1070_0_0j2
  · exact n1070_0_0j3
  · exact n1070_0_0j4
  · exact n1070_0_0j5
  · exact n1070_0_0j6
  · exact n1070_0_0j7
  · exact n1070_0_0j8
  · exact n1070_0_0j9
  · exact n1070_0_0j10
private theorem n1071_0_0j0 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨19,40,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_0_0v (by simp) n1071_0_0t0
private theorem n1071_0_0j1 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨19,40,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_0_0v (by simp) n1071_0_0t1
private theorem n1071_0_0j2 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨19,40,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_0_0v (by simp) n1071_0_0t2
private theorem n1071_0_0j3 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨19,40,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_0_0v (by simp) n1071_0_0t3
private theorem n1071_0_0j9 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨19,40,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_0_0v (by simp) n1071_0_0t9
private theorem n1071_1_0j6 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨2563,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes94) n1071_1_0v (fun _ => activeSpan94) n1071_1_0t6
private theorem n1071_2_0j5 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨607,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_2_0v (by simp) n1071_2_0t5
private theorem n1071_8_0j7 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨158951497,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_8_0v (by simp) n1071_8_0t7
private theorem n1071_8_0j8 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨158951497,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_8_0v (by simp) n1071_8_0t8
private theorem n1071_8_0j10 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨158951497,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_8_0v (by simp) n1071_8_0t10
private theorem n1071_8_1j7 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨158951497,335544320,by decide,by decide⟩ : ℚ) (⟨2682355519,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_8_1v (by simp) n1071_8_1t7
private theorem n1071_8_1j8 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨158951497,335544320,by decide,by decide⟩ : ℚ) (⟨2682355519,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_8_1v (by simp) n1071_8_1t8
private theorem n1071_8_1j10 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨158951497,335544320,by decide,by decide⟩ : ℚ) (⟨2682355519,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_8_1v (by simp) n1071_8_1t10
private theorem n1071_7_0j7 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨2682355519,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1071_8_0j7 n1071_8_1j7
private theorem n1071_7_0j8 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨2682355519,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1071_8_0j8 n1071_8_1j8
private theorem n1071_7_0j10 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨2682355519,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1071_8_0j10 n1071_8_1j10
private theorem n1071_7_1j7 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨2682355519,5662310400,by decide,by decide⟩ : ℚ) (⟨2483753,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_7_1v (by simp) n1071_7_1t7
private theorem n1071_7_1j8 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨2682355519,5662310400,by decide,by decide⟩ : ℚ) (⟨2483753,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_7_1v (by simp) n1071_7_1t8
private theorem n1071_7_1j10 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨2682355519,5662310400,by decide,by decide⟩ : ℚ) (⟨2483753,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_7_1v (by simp) n1071_7_1t10
private theorem n1071_6_0j7 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨2483753,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1071_7_0j7 n1071_7_1j7
private theorem n1071_6_0j8 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨2483753,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1071_7_0j8 n1071_7_1j8
private theorem n1071_6_0j10 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨2483753,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1071_7_0j10 n1071_7_1j10
private theorem n1071_6_1j7 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨2483753,5242880,by decide,by decide⟩ : ℚ) (⟨41916367,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_6_1v (by simp) n1071_6_1t7
private theorem n1071_6_1j8 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨2483753,5242880,by decide,by decide⟩ : ℚ) (⟨41916367,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_6_1v (by simp) n1071_6_1t8
private theorem n1071_6_1j10 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨2483753,5242880,by decide,by decide⟩ : ℚ) (⟨41916367,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_6_1v (by simp) n1071_6_1t10
private theorem n1071_5_0j7 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨41916367,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1071_6_0j7 n1071_6_1j7
private theorem n1071_5_0j8 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨41916367,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1071_6_0j8 n1071_6_1j8
private theorem n1071_5_0j10 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨41916367,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1071_6_0j10 n1071_6_1j10
private theorem n1071_5_1j7 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨41916367,88473600,by decide,by decide⟩ : ℚ) (⟨38817,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_5_1v (by simp) n1071_5_1t7
private theorem n1071_5_1j8 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨41916367,88473600,by decide,by decide⟩ : ℚ) (⟨38817,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_5_1v (by simp) n1071_5_1t8
private theorem n1071_5_1j10 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨41916367,88473600,by decide,by decide⟩ : ℚ) (⟨38817,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_5_1v (by simp) n1071_5_1t10
private theorem n1071_4_0j7 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨38817,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1071_5_0j7 n1071_5_1j7
private theorem n1071_4_0j8 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨38817,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1071_5_0j8 n1071_5_1j8
private theorem n1071_4_0j10 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨38817,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1071_5_0j10 n1071_5_1j10
private theorem n1071_4_1j7 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨38817,81920,by decide,by decide⟩ : ℚ) (⟨655219,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_4_1v (by simp) n1071_4_1t7
private theorem n1071_4_1j8 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨38817,81920,by decide,by decide⟩ : ℚ) (⟨655219,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_4_1v (by simp) n1071_4_1t8
private theorem n1071_4_1j10 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨38817,81920,by decide,by decide⟩ : ℚ) (⟨655219,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_4_1v (by simp) n1071_4_1t10
private theorem n1071_3_0j7 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨655219,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1071_4_0j7 n1071_4_1j7
private theorem n1071_3_0j8 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨655219,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1071_4_0j8 n1071_4_1j8
private theorem n1071_3_0j10 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨655219,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1071_4_0j10 n1071_4_1j10
private theorem n1071_3_1j7 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨655219,1382400,by decide,by decide⟩ : ℚ) (⟨607,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_3_1v (by simp) n1071_3_1t7
private theorem n1071_3_1j8 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨655219,1382400,by decide,by decide⟩ : ℚ) (⟨607,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_3_1v (by simp) n1071_3_1t8
private theorem n1071_3_1j10 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨655219,1382400,by decide,by decide⟩ : ℚ) (⟨607,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_3_1v (by simp) n1071_3_1t10
private theorem n1071_2_0j7 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨607,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1071_3_0j7 n1071_3_1j7
private theorem n1071_2_0j8 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨607,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1071_3_0j8 n1071_3_1j8
private theorem n1071_2_0j10 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨607,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1071_3_0j10 n1071_3_1j10
private theorem n1071_2_1j5 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨607,1280,by decide,by decide⟩ : ℚ) (⟨2563,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_2_1v (by simp) n1071_2_1t5
private theorem n1071_2_1j7 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨607,1280,by decide,by decide⟩ : ℚ) (⟨2563,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_2_1v (by simp) n1071_2_1t7
private theorem n1071_2_1j8 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨607,1280,by decide,by decide⟩ : ℚ) (⟨2563,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_2_1v (by simp) n1071_2_1t8
private theorem n1071_2_1j10 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨607,1280,by decide,by decide⟩ : ℚ) (⟨2563,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_2_1v (by simp) n1071_2_1t10
private theorem n1071_1_0j5 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨2563,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1071_2_0j5 n1071_2_1j5
private theorem n1071_1_0j7 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨2563,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1071_2_0j7 n1071_2_1j7
private theorem n1071_1_0j8 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨2563,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1071_2_0j8 n1071_2_1j8
private theorem n1071_1_0j10 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨2563,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1071_2_0j10 n1071_2_1j10
private theorem n1071_1_1j5 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨2563,5400,by decide,by decide⟩ : ℚ) (⟨19,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_1_1v (by simp) n1071_1_1t5
private theorem n1071_1_1j6 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨2563,5400,by decide,by decide⟩ : ℚ) (⟨19,40,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes94) n1071_1_1v (fun _ => activeSpan94) n1071_1_1t6
private theorem n1071_1_1j7 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨2563,5400,by decide,by decide⟩ : ℚ) (⟨19,40,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_1_1v (by simp) n1071_1_1t7
private theorem n1071_1_1j8 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨2563,5400,by decide,by decide⟩ : ℚ) (⟨19,40,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_1_1v (by simp) n1071_1_1t8
private theorem n1071_1_1j10 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨2563,5400,by decide,by decide⟩ : ℚ) (⟨19,40,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1071_1_1v (by simp) n1071_1_1t10
private theorem n1071_0_0j5 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨19,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1071_1_0j5 n1071_1_1j5
private theorem n1071_0_0j6 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨19,40,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1071_1_0j6 n1071_1_1j6
private theorem n1071_0_0j7 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨19,40,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1071_1_0j7 n1071_1_1j7
private theorem n1071_0_0j8 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨19,40,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1071_1_0j8 n1071_1_1j8
private theorem n1071_0_0j10 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨19,40,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1071_1_0j10 n1071_1_1j10
private theorem n1071_0_0j4 : SpanFeatureComponent (atomOwner ⟨1071,by decide⟩) 94 (⟨1279,2700,by decide,by decide⟩ : ℚ) (⟨19,40,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion101.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1071_valid endpointValue1072_valid endpointPass1071_4
theorem atomReplay1071 : Numerics.SpanFeatureBounds (atomOwner ⟨1071,by decide⟩) (atomSpan ⟨1071,by decide⟩) (atomLeft ⟨1071,by decide⟩) (atomRight ⟨1071,by decide⟩) := by
  have hs : atomSpan ⟨1071,by decide⟩ = 94 := by decide +kernel
  have hl : atomLeft ⟨1071,by decide⟩ = (⟨1279,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1071,by decide⟩ = (⟨19,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1071_0_0j0
  · exact n1071_0_0j1
  · exact n1071_0_0j2
  · exact n1071_0_0j3
  · exact n1071_0_0j4
  · exact n1071_0_0j5
  · exact n1071_0_0j6
  · exact n1071_0_0j7
  · exact n1071_0_0j8
  · exact n1071_0_0j9
  · exact n1071_0_0j10
private theorem n1072_0_0j0 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨19,40,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_0_0v (by simp) n1072_0_0t0
private theorem n1072_0_0j1 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨19,40,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_0_0v (by simp) n1072_0_0t1
private theorem n1072_0_0j2 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨19,40,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_0_0v (by simp) n1072_0_0t2
private theorem n1072_0_0j3 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨19,40,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_0_0v (by simp) n1072_0_0t3
private theorem n1072_0_0j5 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨19,40,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_0_0v (by simp) n1072_0_0t5
private theorem n1072_0_0j6 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨19,40,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes95) n1072_0_0v (fun _ => activeSpan95) n1072_0_0t6
private theorem n1072_0_0j9 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨19,40,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_0_0v (by simp) n1072_0_0t9
private theorem n1072_1_0j7 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨19,40,by decide,by decide⟩ : ℚ) (⟨2567,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_1_0v (by simp) n1072_1_0t7
private theorem n1072_1_0j8 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨19,40,by decide,by decide⟩ : ℚ) (⟨2567,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_1_0v (by simp) n1072_1_0t8
private theorem n1072_1_0j10 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨19,40,by decide,by decide⟩ : ℚ) (⟨2567,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_1_0v (by simp) n1072_1_0t10
private theorem n1072_2_2j7 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨2567,5400,by decide,by decide⟩ : ℚ) (⟨609,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_2_2v (by simp) n1072_2_2t7
private theorem n1072_2_2j8 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨2567,5400,by decide,by decide⟩ : ℚ) (⟨609,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_2_2v (by simp) n1072_2_2t8
private theorem n1072_2_2j10 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨2567,5400,by decide,by decide⟩ : ℚ) (⟨609,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_2_2v (by simp) n1072_2_2t10
private theorem n1072_3_6j7 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨609,1280,by decide,by decide⟩ : ℚ) (⟨658061,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_3_6v (by simp) n1072_3_6t7
private theorem n1072_3_6j8 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨609,1280,by decide,by decide⟩ : ℚ) (⟨658061,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_3_6v (by simp) n1072_3_6t8
private theorem n1072_3_6j10 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨609,1280,by decide,by decide⟩ : ℚ) (⟨658061,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_3_6v (by simp) n1072_3_6t10
private theorem n1072_4_14j7 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨658061,1382400,by decide,by decide⟩ : ℚ) (⟨39007,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_4_14v (by simp) n1072_4_14t7
private theorem n1072_4_14j8 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨658061,1382400,by decide,by decide⟩ : ℚ) (⟨39007,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_4_14v (by simp) n1072_4_14t8
private theorem n1072_4_14j10 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨658061,1382400,by decide,by decide⟩ : ℚ) (⟨39007,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_4_14v (by simp) n1072_4_14t10
private theorem n1072_5_30j7 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨39007,81920,by decide,by decide⟩ : ℚ) (⟨42133553,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_5_30v (by simp) n1072_5_30t7
private theorem n1072_5_30j8 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨39007,81920,by decide,by decide⟩ : ℚ) (⟨42133553,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_5_30v (by simp) n1072_5_30t8
private theorem n1072_5_30j10 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨39007,81920,by decide,by decide⟩ : ℚ) (⟨42133553,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_5_30v (by simp) n1072_5_30t10
private theorem n1072_6_62j7 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨42133553,88473600,by decide,by decide⟩ : ℚ) (⟨2496983,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_6_62v (by simp) n1072_6_62t7
private theorem n1072_6_62j8 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨42133553,88473600,by decide,by decide⟩ : ℚ) (⟨2496983,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_6_62v (by simp) n1072_6_62t8
private theorem n1072_6_62j10 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨42133553,88473600,by decide,by decide⟩ : ℚ) (⟨2496983,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_6_62v (by simp) n1072_6_62t10
private theorem n1072_7_126j7 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨2496983,5242880,by decide,by decide⟩ : ℚ) (⟨2696839361,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_7_126v (by simp) n1072_7_126t7
private theorem n1072_7_126j8 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨2496983,5242880,by decide,by decide⟩ : ℚ) (⟨2696839361,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_7_126v (by simp) n1072_7_126t8
private theorem n1072_7_126j10 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨2496983,5242880,by decide,by decide⟩ : ℚ) (⟨2696839361,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_7_126v (by simp) n1072_7_126t10
private theorem n1072_8_254j7 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨2696839361,5662310400,by decide,by decide⟩ : ℚ) (⟨159815607,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_8_254v (by simp) n1072_8_254t7
private theorem n1072_8_254j8 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨2696839361,5662310400,by decide,by decide⟩ : ℚ) (⟨159815607,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_8_254v (by simp) n1072_8_254t8
private theorem n1072_8_254j10 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨2696839361,5662310400,by decide,by decide⟩ : ℚ) (⟨159815607,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_8_254v (by simp) n1072_8_254t10
private theorem n1072_8_255j7 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨159815607,335544320,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_8_255v (by simp) n1072_8_255t7
private theorem n1072_8_255j8 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨159815607,335544320,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_8_255v (by simp) n1072_8_255t8
private theorem n1072_8_255j10 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨159815607,335544320,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1072_8_255v (by simp) n1072_8_255t10
private theorem n1072_7_127j7 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨2696839361,5662310400,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1072_8_254j7 n1072_8_255j7
private theorem n1072_7_127j8 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨2696839361,5662310400,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1072_8_254j8 n1072_8_255j8
private theorem n1072_7_127j10 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨2696839361,5662310400,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1072_8_254j10 n1072_8_255j10
private theorem n1072_6_63j7 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨2496983,5242880,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1072_7_126j7 n1072_7_127j7
private theorem n1072_6_63j8 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨2496983,5242880,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1072_7_126j8 n1072_7_127j8
private theorem n1072_6_63j10 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨2496983,5242880,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1072_7_126j10 n1072_7_127j10
private theorem n1072_5_31j7 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨42133553,88473600,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1072_6_62j7 n1072_6_63j7
private theorem n1072_5_31j8 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨42133553,88473600,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1072_6_62j8 n1072_6_63j8
private theorem n1072_5_31j10 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨42133553,88473600,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1072_6_62j10 n1072_6_63j10
private theorem n1072_4_15j7 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨39007,81920,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1072_5_30j7 n1072_5_31j7
private theorem n1072_4_15j8 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨39007,81920,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1072_5_30j8 n1072_5_31j8
private theorem n1072_4_15j10 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨39007,81920,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1072_5_30j10 n1072_5_31j10
private theorem n1072_3_7j7 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨658061,1382400,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1072_4_14j7 n1072_4_15j7
private theorem n1072_3_7j8 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨658061,1382400,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1072_4_14j8 n1072_4_15j8
private theorem n1072_3_7j10 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨658061,1382400,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1072_4_14j10 n1072_4_15j10
private theorem n1072_2_3j7 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨609,1280,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1072_3_6j7 n1072_3_7j7
private theorem n1072_2_3j8 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨609,1280,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1072_3_6j8 n1072_3_7j8
private theorem n1072_2_3j10 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨609,1280,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1072_3_6j10 n1072_3_7j10
private theorem n1072_1_1j7 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨2567,5400,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1072_2_2j7 n1072_2_3j7
private theorem n1072_1_1j8 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨2567,5400,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1072_2_2j8 n1072_2_3j8
private theorem n1072_1_1j10 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨2567,5400,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1072_2_2j10 n1072_2_3j10
private theorem n1072_0_0j7 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨19,40,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1072_1_0j7 n1072_1_1j7
private theorem n1072_0_0j8 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨19,40,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1072_1_0j8 n1072_1_1j8
private theorem n1072_0_0j10 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨19,40,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1072_1_0j10 n1072_1_1j10
private theorem n1072_0_0j4 : SpanFeatureComponent (atomOwner ⟨1072,by decide⟩) 95 (⟨19,40,by decide,by decide⟩ : ℚ) (⟨643,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion102.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1072_valid endpointValue1073_valid endpointPass1072_4
theorem atomReplay1072 : Numerics.SpanFeatureBounds (atomOwner ⟨1072,by decide⟩) (atomSpan ⟨1072,by decide⟩) (atomLeft ⟨1072,by decide⟩) (atomRight ⟨1072,by decide⟩) := by
  have hs : atomSpan ⟨1072,by decide⟩ = 95 := by decide +kernel
  have hl : atomLeft ⟨1072,by decide⟩ = (⟨19,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1072,by decide⟩ = (⟨643,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1072_0_0j0
  · exact n1072_0_0j1
  · exact n1072_0_0j2
  · exact n1072_0_0j3
  · exact n1072_0_0j4
  · exact n1072_0_0j5
  · exact n1072_0_0j6
  · exact n1072_0_0j7
  · exact n1072_0_0j8
  · exact n1072_0_0j9
  · exact n1072_0_0j10
private theorem n1073_0_0j0 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_0_0v (by simp) n1073_0_0t0
private theorem n1073_0_0j1 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_0_0v (by simp) n1073_0_0t1
private theorem n1073_0_0j2 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_0_0v (by simp) n1073_0_0t2
private theorem n1073_0_0j3 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_0_0v (by simp) n1073_0_0t3
private theorem n1073_0_0j9 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_0_0v (by simp) n1073_0_0t9
private theorem n1073_2_0j5 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨16481,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_2_0v (by simp) n1073_2_0t5
private theorem n1073_2_0j6 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨16481,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes95) n1073_2_0v (fun _ => activeSpan95) n1073_2_0t6
private theorem n1073_8_0j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨863035735,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_8_0v (by simp) n1073_8_0t7
private theorem n1073_8_0j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨863035735,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_8_0v (by simp) n1073_8_0t8
private theorem n1073_8_0j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨863035735,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_8_0v (by simp) n1073_8_0t10
private theorem n1073_8_1j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨863035735,1811939328,by decide,by decide⟩ : ℚ) (⟨99890221,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_8_1v (by simp) n1073_8_1t7
private theorem n1073_8_1j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨863035735,1811939328,by decide,by decide⟩ : ℚ) (⟨99890221,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_8_1v (by simp) n1073_8_1t8
private theorem n1073_8_1j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨863035735,1811939328,by decide,by decide⟩ : ℚ) (⟨99890221,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_8_1v (by simp) n1073_8_1t10
private theorem n1073_7_0j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨99890221,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1073_8_0j7 n1073_8_1j7
private theorem n1073_7_0j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨99890221,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1073_8_0j8 n1073_8_1j8
private theorem n1073_7_0j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨99890221,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1073_8_0j10 n1073_8_1j10
private theorem n1073_7_1j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨99890221,209715200,by decide,by decide⟩ : ℚ) (⟨67428371,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_7_1v (by simp) n1073_7_1t7
private theorem n1073_7_1j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨99890221,209715200,by decide,by decide⟩ : ℚ) (⟨67428371,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_7_1v (by simp) n1073_7_1t8
private theorem n1073_7_1j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨99890221,209715200,by decide,by decide⟩ : ℚ) (⟨67428371,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_7_1v (by simp) n1073_7_1t10
private theorem n1073_6_0j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨67428371,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1073_7_0j7 n1073_7_1j7
private theorem n1073_6_0j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨67428371,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1073_7_0j8 n1073_7_1j8
private theorem n1073_6_0j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨67428371,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1073_7_0j10 n1073_7_1j10
private theorem n1073_6_1j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨67428371,141557760,by decide,by decide⟩ : ℚ) (⟨1560957,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_6_1v (by simp) n1073_6_1t7
private theorem n1073_6_1j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨67428371,141557760,by decide,by decide⟩ : ℚ) (⟨1560957,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_6_1v (by simp) n1073_6_1t8
private theorem n1073_6_1j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨67428371,141557760,by decide,by decide⟩ : ℚ) (⟨1560957,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_6_1v (by simp) n1073_6_1t10
private theorem n1073_5_0j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨1560957,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1073_6_0j7 n1073_6_1j7
private theorem n1073_5_0j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨1560957,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1073_6_0j8 n1073_6_1j8
private theorem n1073_5_0j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨1560957,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1073_6_0j10 n1073_6_1j10
private theorem n1073_5_1j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨1560957,3276800,by decide,by decide⟩ : ℚ) (⟨1053803,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_5_1v (by simp) n1073_5_1t7
private theorem n1073_5_1j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨1560957,3276800,by decide,by decide⟩ : ℚ) (⟨1053803,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_5_1v (by simp) n1073_5_1t8
private theorem n1073_5_1j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨1560957,3276800,by decide,by decide⟩ : ℚ) (⟨1053803,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_5_1v (by simp) n1073_5_1t10
private theorem n1073_4_0j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨1053803,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1073_5_0j7 n1073_5_1j7
private theorem n1073_4_0j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨1053803,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1073_5_0j8 n1073_5_1j8
private theorem n1073_4_0j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨1053803,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1073_5_0j10 n1073_5_1j10
private theorem n1073_4_1j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨1053803,2211840,by decide,by decide⟩ : ℚ) (⟨24401,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_4_1v (by simp) n1073_4_1t7
private theorem n1073_4_1j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨1053803,2211840,by decide,by decide⟩ : ℚ) (⟨24401,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_4_1v (by simp) n1073_4_1t8
private theorem n1073_4_1j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨1053803,2211840,by decide,by decide⟩ : ℚ) (⟨24401,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_4_1v (by simp) n1073_4_1t10
private theorem n1073_3_0j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨24401,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1073_4_0j7 n1073_4_1j7
private theorem n1073_3_0j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨24401,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1073_4_0j8 n1073_4_1j8
private theorem n1073_3_0j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨24401,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1073_4_0j10 n1073_4_1j10
private theorem n1073_3_1j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨24401,51200,by decide,by decide⟩ : ℚ) (⟨16481,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_3_1v (by simp) n1073_3_1t7
private theorem n1073_3_1j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨24401,51200,by decide,by decide⟩ : ℚ) (⟨16481,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_3_1v (by simp) n1073_3_1t8
private theorem n1073_3_1j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨24401,51200,by decide,by decide⟩ : ℚ) (⟨16481,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_3_1v (by simp) n1073_3_1t10
private theorem n1073_2_0j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨16481,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1073_3_0j7 n1073_3_1j7
private theorem n1073_2_0j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨16481,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1073_3_0j8 n1073_3_1j8
private theorem n1073_2_0j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨16481,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1073_3_0j10 n1073_3_1j10
private theorem n1073_2_1j5 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨16481,34560,by decide,by decide⟩ : ℚ) (⟨191,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_2_1v (by simp) n1073_2_1t5
private theorem n1073_2_1j6 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨16481,34560,by decide,by decide⟩ : ℚ) (⟨191,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes95) n1073_2_1v (fun _ => activeSpan95) n1073_2_1t6
private theorem n1073_2_1j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨16481,34560,by decide,by decide⟩ : ℚ) (⟨191,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_2_1v (by simp) n1073_2_1t7
private theorem n1073_2_1j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨16481,34560,by decide,by decide⟩ : ℚ) (⟨191,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_2_1v (by simp) n1073_2_1t8
private theorem n1073_2_1j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨16481,34560,by decide,by decide⟩ : ℚ) (⟨191,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_2_1v (by simp) n1073_2_1t10
private theorem n1073_1_0j5 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨191,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1073_2_0j5 n1073_2_1j5
private theorem n1073_1_0j6 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨191,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1073_2_0j6 n1073_2_1j6
private theorem n1073_1_0j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨191,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1073_2_0j7 n1073_2_1j7
private theorem n1073_1_0j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨191,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1073_2_0j8 n1073_2_1j8
private theorem n1073_1_0j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨191,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1073_2_0j10 n1073_2_1j10
private theorem n1073_1_1j5 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨191,400,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_1_1v (by simp) n1073_1_1t5
private theorem n1073_1_1j6 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨191,400,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes95) n1073_1_1v (fun _ => activeSpan95) n1073_1_1t6
private theorem n1073_2_2j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨191,400,by decide,by decide⟩ : ℚ) (⟨82619,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_2_2v (by simp) n1073_2_2t7
private theorem n1073_2_2j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨191,400,by decide,by decide⟩ : ℚ) (⟨82619,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_2_2v (by simp) n1073_2_2t8
private theorem n1073_2_2j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨191,400,by decide,by decide⟩ : ℚ) (⟨82619,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_2_2v (by simp) n1073_2_2t10
private theorem n1073_3_6j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨82619,172800,by decide,by decide⟩ : ℚ) (⟨4899,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_3_6v (by simp) n1073_3_6t7
private theorem n1073_3_6j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨82619,172800,by decide,by decide⟩ : ℚ) (⟨4899,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_3_6v (by simp) n1073_3_6t8
private theorem n1073_3_6j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨82619,172800,by decide,by decide⟩ : ℚ) (⟨4899,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_3_6v (by simp) n1073_3_6t10
private theorem n1073_4_14j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨4899,10240,by decide,by decide⟩ : ℚ) (⟨5292521,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_4_14v (by simp) n1073_4_14t7
private theorem n1073_4_14j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨4899,10240,by decide,by decide⟩ : ℚ) (⟨5292521,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_4_14v (by simp) n1073_4_14t8
private theorem n1073_4_14j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨4899,10240,by decide,by decide⟩ : ℚ) (⟨5292521,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_4_14v (by simp) n1073_4_14t10
private theorem n1073_5_30j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨5292521,11059200,by decide,by decide⟩ : ℚ) (⟨1568387,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_5_30v (by simp) n1073_5_30t7
private theorem n1073_5_30j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨5292521,11059200,by decide,by decide⟩ : ℚ) (⟨1568387,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_5_30v (by simp) n1073_5_30t8
private theorem n1073_5_30j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨5292521,11059200,by decide,by decide⟩ : ℚ) (⟨1568387,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_5_30v (by simp) n1073_5_30t10
private theorem n1073_6_62j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨1568387,3276800,by decide,by decide⟩ : ℚ) (⟨338796449,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_6_62v (by simp) n1073_6_62t7
private theorem n1073_6_62j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨1568387,3276800,by decide,by decide⟩ : ℚ) (⟨338796449,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_6_62v (by simp) n1073_6_62t8
private theorem n1073_6_62j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨1568387,3276800,by decide,by decide⟩ : ℚ) (⟨338796449,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_6_62v (by simp) n1073_6_62t10
private theorem n1073_7_126j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨338796449,707788800,by decide,by decide⟩ : ℚ) (⟨20077559,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_7_126v (by simp) n1073_7_126t7
private theorem n1073_7_126j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨338796449,707788800,by decide,by decide⟩ : ℚ) (⟨20077559,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_7_126v (by simp) n1073_7_126t8
private theorem n1073_7_126j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨338796449,707788800,by decide,by decide⟩ : ℚ) (⟨20077559,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_7_126v (by simp) n1073_7_126t10
private theorem n1073_8_254j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨20077559,41943040,by decide,by decide⟩ : ℚ) (⟨21684158081,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_8_254v (by simp) n1073_8_254t7
private theorem n1073_8_254j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨20077559,41943040,by decide,by decide⟩ : ℚ) (⟨21684158081,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_8_254v (by simp) n1073_8_254t8
private theorem n1073_8_254j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨20077559,41943040,by decide,by decide⟩ : ℚ) (⟨21684158081,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_8_254v (by simp) n1073_8_254t10
private theorem n1073_8_255j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨21684158081,45298483200,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_8_255v (by simp) n1073_8_255t7
private theorem n1073_8_255j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨21684158081,45298483200,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_8_255v (by simp) n1073_8_255t8
private theorem n1073_8_255j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨21684158081,45298483200,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1073_8_255v (by simp) n1073_8_255t10
private theorem n1073_7_127j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨20077559,41943040,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1073_8_254j7 n1073_8_255j7
private theorem n1073_7_127j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨20077559,41943040,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1073_8_254j8 n1073_8_255j8
private theorem n1073_7_127j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨20077559,41943040,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1073_8_254j10 n1073_8_255j10
private theorem n1073_6_63j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨338796449,707788800,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1073_7_126j7 n1073_7_127j7
private theorem n1073_6_63j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨338796449,707788800,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1073_7_126j8 n1073_7_127j8
private theorem n1073_6_63j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨338796449,707788800,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1073_7_126j10 n1073_7_127j10
private theorem n1073_5_31j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨1568387,3276800,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1073_6_62j7 n1073_6_63j7
private theorem n1073_5_31j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨1568387,3276800,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1073_6_62j8 n1073_6_63j8
private theorem n1073_5_31j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨1568387,3276800,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1073_6_62j10 n1073_6_63j10
private theorem n1073_4_15j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨5292521,11059200,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1073_5_30j7 n1073_5_31j7
private theorem n1073_4_15j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨5292521,11059200,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1073_5_30j8 n1073_5_31j8
private theorem n1073_4_15j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨5292521,11059200,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1073_5_30j10 n1073_5_31j10
private theorem n1073_3_7j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨4899,10240,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1073_4_14j7 n1073_4_15j7
private theorem n1073_3_7j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨4899,10240,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1073_4_14j8 n1073_4_15j8
private theorem n1073_3_7j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨4899,10240,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1073_4_14j10 n1073_4_15j10
private theorem n1073_2_3j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨82619,172800,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1073_3_6j7 n1073_3_7j7
private theorem n1073_2_3j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨82619,172800,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1073_3_6j8 n1073_3_7j8
private theorem n1073_2_3j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨82619,172800,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1073_3_6j10 n1073_3_7j10
private theorem n1073_1_1j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨191,400,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1073_2_2j7 n1073_2_3j7
private theorem n1073_1_1j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨191,400,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1073_2_2j8 n1073_2_3j8
private theorem n1073_1_1j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨191,400,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1073_2_2j10 n1073_2_3j10
private theorem n1073_0_0j5 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1073_1_0j5 n1073_1_1j5
private theorem n1073_0_0j6 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1073_1_0j6 n1073_1_1j6
private theorem n1073_0_0j7 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1073_1_0j7 n1073_1_1j7
private theorem n1073_0_0j8 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1073_1_0j8 n1073_1_1j8
private theorem n1073_0_0j10 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1073_1_0j10 n1073_1_1j10
private theorem n1073_0_0j4 : SpanFeatureComponent (atomOwner ⟨1073,by decide⟩) 95 (⟨643,1350,by decide,by decide⟩ : ℚ) (⟨517,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion102.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1073_valid endpointValue1074_valid endpointPass1073_4
theorem atomReplay1073 : Numerics.SpanFeatureBounds (atomOwner ⟨1073,by decide⟩) (atomSpan ⟨1073,by decide⟩) (atomLeft ⟨1073,by decide⟩) (atomRight ⟨1073,by decide⟩) := by
  have hs : atomSpan ⟨1073,by decide⟩ = 95 := by decide +kernel
  have hl : atomLeft ⟨1073,by decide⟩ = (⟨643,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1073,by decide⟩ = (⟨517,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1073_0_0j0
  · exact n1073_0_0j1
  · exact n1073_0_0j2
  · exact n1073_0_0j3
  · exact n1073_0_0j4
  · exact n1073_0_0j5
  · exact n1073_0_0j6
  · exact n1073_0_0j7
  · exact n1073_0_0j8
  · exact n1073_0_0j9
  · exact n1073_0_0j10
private theorem n1074_0_0j0 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_0_0v (by simp) n1074_0_0t0
private theorem n1074_0_0j1 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_0_0v (by simp) n1074_0_0t1
private theorem n1074_0_0j2 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_0_0v (by simp) n1074_0_0t2
private theorem n1074_0_0j3 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_0_0v (by simp) n1074_0_0t3
private theorem n1074_0_0j9 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_0_0v (by simp) n1074_0_0t9
private theorem n1074_2_0j5 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨3067,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_2_0v (by simp) n1074_2_0t5
private theorem n1074_2_0j6 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨3067,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes95) n1074_2_0v (fun _ => activeSpan95) n1074_2_0t6
private theorem n1074_8_0j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨803146093,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_8_0v (by simp) n1074_8_0t7
private theorem n1074_8_0j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨803146093,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_8_0v (by simp) n1074_8_0t8
private theorem n1074_8_0j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨803146093,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_8_0v (by simp) n1074_8_0t10
private theorem n1074_8_1j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨803146093,1677721600,by decide,by decide⟩ : ℚ) (⟨2710667071,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_8_1v (by simp) n1074_8_1t7
private theorem n1074_8_1j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨803146093,1677721600,by decide,by decide⟩ : ℚ) (⟨2710667071,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_8_1v (by simp) n1074_8_1t8
private theorem n1074_8_1j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨803146093,1677721600,by decide,by decide⟩ : ℚ) (⟨2710667071,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_8_1v (by simp) n1074_8_1t10
private theorem n1074_7_0j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨2710667071,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1074_8_0j7 n1074_8_1j7
private theorem n1074_7_0j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨2710667071,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1074_8_0j8 n1074_8_1j8
private theorem n1074_7_0j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨2710667071,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1074_8_0j10 n1074_8_1j10
private theorem n1074_7_1j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨2710667071,5662310400,by decide,by decide⟩ : ℚ) (⟨12549837,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_7_1v (by simp) n1074_7_1t7
private theorem n1074_7_1j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨2710667071,5662310400,by decide,by decide⟩ : ℚ) (⟨12549837,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_7_1v (by simp) n1074_7_1t8
private theorem n1074_7_1j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨2710667071,5662310400,by decide,by decide⟩ : ℚ) (⟨12549837,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_7_1v (by simp) n1074_7_1t10
private theorem n1074_6_0j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨12549837,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1074_7_0j7 n1074_7_1j7
private theorem n1074_6_0j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨12549837,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1074_7_0j8 n1074_7_1j8
private theorem n1074_6_0j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨12549837,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1074_7_0j10 n1074_7_1j10
private theorem n1074_6_1j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨12549837,26214400,by decide,by decide⟩ : ℚ) (⟨8471747,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_6_1v (by simp) n1074_6_1t7
private theorem n1074_6_1j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨12549837,26214400,by decide,by decide⟩ : ℚ) (⟨8471747,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_6_1v (by simp) n1074_6_1t8
private theorem n1074_6_1j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨12549837,26214400,by decide,by decide⟩ : ℚ) (⟨8471747,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_6_1v (by simp) n1074_6_1t10
private theorem n1074_5_0j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨8471747,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1074_6_0j7 n1074_6_1j7
private theorem n1074_5_0j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨8471747,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1074_6_0j8 n1074_6_1j8
private theorem n1074_5_0j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨8471747,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1074_6_0j10 n1074_6_1j10
private theorem n1074_5_1j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨8471747,17694720,by decide,by decide⟩ : ℚ) (⟨196133,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_5_1v (by simp) n1074_5_1t7
private theorem n1074_5_1j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨8471747,17694720,by decide,by decide⟩ : ℚ) (⟨196133,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_5_1v (by simp) n1074_5_1t8
private theorem n1074_5_1j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨8471747,17694720,by decide,by decide⟩ : ℚ) (⟨196133,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_5_1v (by simp) n1074_5_1t10
private theorem n1074_4_0j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨196133,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1074_5_0j7 n1074_5_1j7
private theorem n1074_4_0j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨196133,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1074_5_0j8 n1074_5_1j8
private theorem n1074_4_0j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨196133,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1074_5_0j10 n1074_5_1j10
private theorem n1074_4_1j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨196133,409600,by decide,by decide⟩ : ℚ) (⟨662131,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_4_1v (by simp) n1074_4_1t7
private theorem n1074_4_1j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨196133,409600,by decide,by decide⟩ : ℚ) (⟨662131,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_4_1v (by simp) n1074_4_1t8
private theorem n1074_4_1j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨196133,409600,by decide,by decide⟩ : ℚ) (⟨662131,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_4_1v (by simp) n1074_4_1t10
private theorem n1074_3_0j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨662131,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1074_4_0j7 n1074_4_1j7
private theorem n1074_3_0j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨662131,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1074_4_0j8 n1074_4_1j8
private theorem n1074_3_0j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨662131,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1074_4_0j10 n1074_4_1j10
private theorem n1074_3_1j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨662131,1382400,by decide,by decide⟩ : ℚ) (⟨3067,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_3_1v (by simp) n1074_3_1t7
private theorem n1074_3_1j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨662131,1382400,by decide,by decide⟩ : ℚ) (⟨3067,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_3_1v (by simp) n1074_3_1t8
private theorem n1074_3_1j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨662131,1382400,by decide,by decide⟩ : ℚ) (⟨3067,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_3_1v (by simp) n1074_3_1t10
private theorem n1074_2_0j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨3067,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1074_3_0j7 n1074_3_1j7
private theorem n1074_2_0j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨3067,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1074_3_0j8 n1074_3_1j8
private theorem n1074_2_0j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨3067,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1074_3_0j10 n1074_3_1j10
private theorem n1074_2_1j5 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨3067,6400,by decide,by decide⟩ : ℚ) (⟨259,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_2_1v (by simp) n1074_2_1t5
private theorem n1074_2_1j6 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨3067,6400,by decide,by decide⟩ : ℚ) (⟨259,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes95) n1074_2_1v (fun _ => activeSpan95) n1074_2_1t6
private theorem n1074_2_1j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨3067,6400,by decide,by decide⟩ : ℚ) (⟨259,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_2_1v (by simp) n1074_2_1t7
private theorem n1074_2_1j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨3067,6400,by decide,by decide⟩ : ℚ) (⟨259,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_2_1v (by simp) n1074_2_1t8
private theorem n1074_2_1j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨3067,6400,by decide,by decide⟩ : ℚ) (⟨259,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_2_1v (by simp) n1074_2_1t10
private theorem n1074_1_0j5 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨259,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1074_2_0j5 n1074_2_1j5
private theorem n1074_1_0j6 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨259,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1074_2_0j6 n1074_2_1j6
private theorem n1074_1_0j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨259,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1074_2_0j7 n1074_2_1j7
private theorem n1074_1_0j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨259,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1074_2_0j8 n1074_2_1j8
private theorem n1074_1_0j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨259,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1074_2_0j10 n1074_2_1j10
private theorem n1074_1_1j5 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨259,540,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_1_1v (by simp) n1074_1_1t5
private theorem n1074_1_1j6 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨259,540,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes95) n1074_1_1v (fun _ => activeSpan95) n1074_1_1t6
private theorem n1074_3_4j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨259,540,by decide,by decide⟩ : ℚ) (⟨4913,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_3_4v (by simp) n1074_3_4t7
private theorem n1074_3_4j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨259,540,by decide,by decide⟩ : ℚ) (⟨4913,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_3_4v (by simp) n1074_3_4t8
private theorem n1074_3_4j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨259,540,by decide,by decide⟩ : ℚ) (⟨4913,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_3_4v (by simp) n1074_3_4t10
private theorem n1074_3_5j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨4913,10240,by decide,by decide⟩ : ℚ) (⟨82927,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_3_5v (by simp) n1074_3_5t7
private theorem n1074_3_5j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨4913,10240,by decide,by decide⟩ : ℚ) (⟨82927,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_3_5v (by simp) n1074_3_5t8
private theorem n1074_3_5j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨4913,10240,by decide,by decide⟩ : ℚ) (⟨82927,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_3_5v (by simp) n1074_3_5t10
private theorem n1074_2_2j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨259,540,by decide,by decide⟩ : ℚ) (⟨82927,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1074_3_4j7 n1074_3_5j7
private theorem n1074_2_2j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨259,540,by decide,by decide⟩ : ℚ) (⟨82927,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1074_3_4j8 n1074_3_5j8
private theorem n1074_2_2j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨259,540,by decide,by decide⟩ : ℚ) (⟨82927,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1074_3_4j10 n1074_3_5j10
private theorem n1074_4_12j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨82927,172800,by decide,by decide⟩ : ℚ) (⟨39317,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_4_12v (by simp) n1074_4_12t7
private theorem n1074_4_12j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨82927,172800,by decide,by decide⟩ : ℚ) (⟨39317,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_4_12v (by simp) n1074_4_12t8
private theorem n1074_4_12j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨82927,172800,by decide,by decide⟩ : ℚ) (⟨39317,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_4_12v (by simp) n1074_4_12t10
private theorem n1074_4_13j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨39317,81920,by decide,by decide⟩ : ℚ) (⟨663517,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_4_13v (by simp) n1074_4_13t7
private theorem n1074_4_13j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨39317,81920,by decide,by decide⟩ : ℚ) (⟨663517,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_4_13v (by simp) n1074_4_13t8
private theorem n1074_4_13j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨39317,81920,by decide,by decide⟩ : ℚ) (⟨663517,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_4_13v (by simp) n1074_4_13t10
private theorem n1074_3_6j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨82927,172800,by decide,by decide⟩ : ℚ) (⟨663517,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1074_4_12j7 n1074_4_13j7
private theorem n1074_3_6j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨82927,172800,by decide,by decide⟩ : ℚ) (⟨663517,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1074_4_12j8 n1074_4_13j8
private theorem n1074_3_6j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨82927,172800,by decide,by decide⟩ : ℚ) (⟨663517,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1074_4_12j10 n1074_4_13j10
private theorem n1074_5_28j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨663517,1382400,by decide,by decide⟩ : ℚ) (⟨1572817,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_5_28v (by simp) n1074_5_28t7
private theorem n1074_5_28j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨663517,1382400,by decide,by decide⟩ : ℚ) (⟨1572817,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_5_28v (by simp) n1074_5_28t8
private theorem n1074_5_28j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨663517,1382400,by decide,by decide⟩ : ℚ) (⟨1572817,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_5_28v (by simp) n1074_5_28t10
private theorem n1074_5_29j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨1572817,3276800,by decide,by decide⟩ : ℚ) (⟨1061669,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_5_29v (by simp) n1074_5_29t7
private theorem n1074_5_29j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨1572817,3276800,by decide,by decide⟩ : ℚ) (⟨1061669,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_5_29v (by simp) n1074_5_29t8
private theorem n1074_5_29j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨1572817,3276800,by decide,by decide⟩ : ℚ) (⟨1061669,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_5_29v (by simp) n1074_5_29t10
private theorem n1074_4_14j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨663517,1382400,by decide,by decide⟩ : ℚ) (⟨1061669,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1074_5_28j7 n1074_5_29j7
private theorem n1074_4_14j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨663517,1382400,by decide,by decide⟩ : ℚ) (⟨1061669,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1074_5_28j8 n1074_5_29j8
private theorem n1074_4_14j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨663517,1382400,by decide,by decide⟩ : ℚ) (⟨1061669,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1074_5_28j10 n1074_5_29j10
private theorem n1074_5_30j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨1061669,2211840,by decide,by decide⟩ : ℚ) (⟨8493437,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_5_30v (by simp) n1074_5_30t7
private theorem n1074_5_30j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨1061669,2211840,by decide,by decide⟩ : ℚ) (⟨8493437,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_5_30v (by simp) n1074_5_30t8
private theorem n1074_6_60j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨1061669,2211840,by decide,by decide⟩ : ℚ) (⟨12582817,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_6_60v (by simp) n1074_6_60t10
private theorem n1074_6_61j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨12582817,26214400,by decide,by decide⟩ : ℚ) (⟨8493437,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_6_61v (by simp) n1074_6_61t10
private theorem n1074_5_30j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨1061669,2211840,by decide,by decide⟩ : ℚ) (⟨8493437,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1074_6_60j10 n1074_6_61j10
private theorem n1074_6_62j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨8493437,17694720,by decide,by decide⟩ : ℚ) (⟨339738337,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_6_62v (by simp) n1074_6_62t7
private theorem n1074_6_62j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨8493437,17694720,by decide,by decide⟩ : ℚ) (⟨339738337,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_6_62v (by simp) n1074_6_62t8
private theorem n1074_6_62j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨8493437,17694720,by decide,by decide⟩ : ℚ) (⟨339738337,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_6_62v (by simp) n1074_6_62t10
private theorem n1074_6_63j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨339738337,707788800,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_6_63v (by simp) n1074_6_63t7
private theorem n1074_6_63j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨339738337,707788800,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_6_63v (by simp) n1074_6_63t8
private theorem n1074_7_126j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨339738337,707788800,by decide,by decide⟩ : ℚ) (⟨2717908417,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_7_126v (by simp) n1074_7_126t10
private theorem n1074_7_127j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨2717908417,5662310400,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1074_7_127v (by simp) n1074_7_127t10
private theorem n1074_6_63j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨339738337,707788800,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1074_7_126j10 n1074_7_127j10
private theorem n1074_5_31j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨8493437,17694720,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1074_6_62j7 n1074_6_63j7
private theorem n1074_5_31j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨8493437,17694720,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1074_6_62j8 n1074_6_63j8
private theorem n1074_5_31j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨8493437,17694720,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1074_6_62j10 n1074_6_63j10
private theorem n1074_4_15j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨1061669,2211840,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1074_5_30j7 n1074_5_31j7
private theorem n1074_4_15j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨1061669,2211840,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1074_5_30j8 n1074_5_31j8
private theorem n1074_4_15j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨1061669,2211840,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1074_5_30j10 n1074_5_31j10
private theorem n1074_3_7j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨663517,1382400,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1074_4_14j7 n1074_4_15j7
private theorem n1074_3_7j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨663517,1382400,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1074_4_14j8 n1074_4_15j8
private theorem n1074_3_7j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨663517,1382400,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1074_4_14j10 n1074_4_15j10
private theorem n1074_2_3j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨82927,172800,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1074_3_6j7 n1074_3_7j7
private theorem n1074_2_3j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨82927,172800,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1074_3_6j8 n1074_3_7j8
private theorem n1074_2_3j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨82927,172800,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1074_3_6j10 n1074_3_7j10
private theorem n1074_1_1j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨259,540,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1074_2_2j7 n1074_2_3j7
private theorem n1074_1_1j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨259,540,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1074_2_2j8 n1074_2_3j8
private theorem n1074_1_1j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨259,540,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1074_2_2j10 n1074_2_3j10
private theorem n1074_0_0j5 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1074_1_0j5 n1074_1_1j5
private theorem n1074_0_0j6 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1074_1_0j6 n1074_1_1j6
private theorem n1074_0_0j7 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1074_1_0j7 n1074_1_1j7
private theorem n1074_0_0j8 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1074_1_0j8 n1074_1_1j8
private theorem n1074_0_0j10 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1074_1_0j10 n1074_1_1j10
private theorem n1074_0_0j4 : SpanFeatureComponent (atomOwner ⟨1074,by decide⟩) 95 (⟨517,1080,by decide,by decide⟩ : ℚ) (⟨12,25,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion102.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1074_valid endpointValue1075_valid endpointPass1074_4
theorem atomReplay1074 : Numerics.SpanFeatureBounds (atomOwner ⟨1074,by decide⟩) (atomSpan ⟨1074,by decide⟩) (atomLeft ⟨1074,by decide⟩) (atomRight ⟨1074,by decide⟩) := by
  have hs : atomSpan ⟨1074,by decide⟩ = 95 := by decide +kernel
  have hl : atomLeft ⟨1074,by decide⟩ = (⟨517,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1074,by decide⟩ = (⟨12,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1074_0_0j0
  · exact n1074_0_0j1
  · exact n1074_0_0j2
  · exact n1074_0_0j3
  · exact n1074_0_0j4
  · exact n1074_0_0j5
  · exact n1074_0_0j6
  · exact n1074_0_0j7
  · exact n1074_0_0j8
  · exact n1074_0_0j9
  · exact n1074_0_0j10
private theorem n1075_0_0j0 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_0_0v (by simp) n1075_0_0t0
private theorem n1075_0_0j1 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_0_0v (by simp) n1075_0_0t1
private theorem n1075_0_0j2 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_0_0v (by simp) n1075_0_0t2
private theorem n1075_0_0j3 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_0_0v (by simp) n1075_0_0t3
private theorem n1075_0_0j9 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_0_0v (by simp) n1075_0_0t9
private theorem n1075_1_0j6 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨1297,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes96) n1075_1_0v (fun _ => activeSpan96) n1075_1_0t6
private theorem n1075_2_0j5 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨82961,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_2_0v (by simp) n1075_2_0t5
private theorem n1075_4_0j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨5308487,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_4_0v (by simp) n1075_4_0t8
private theorem n1075_7_0j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨2717909567,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_7_0v (by simp) n1075_7_0t10
private theorem n1075_8_0j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨21743273087,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_8_0v (by simp) n1075_8_0t7
private theorem n1075_8_1j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨21743273087,45298483200,by decide,by decide⟩ : ℚ) (⟨2717909567,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_8_1v (by simp) n1075_8_1t7
private theorem n1075_7_0j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨2717909567,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1075_8_0j7 n1075_8_1j7
private theorem n1075_7_1j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨2717909567,5662310400,by decide,by decide⟩ : ℚ) (⟨339738911,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_7_1v (by simp) n1075_7_1t7
private theorem n1075_7_1j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨2717909567,5662310400,by decide,by decide⟩ : ℚ) (⟨339738911,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_7_1v (by simp) n1075_7_1t10
private theorem n1075_6_0j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨339738911,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1075_7_0j7 n1075_7_1j7
private theorem n1075_6_0j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨339738911,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1075_7_0j10 n1075_7_1j10
private theorem n1075_6_1j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨339738911,707788800,by decide,by decide⟩ : ℚ) (⟨42467471,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_6_1v (by simp) n1075_6_1t10
private theorem n1075_7_2j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨339738911,707788800,by decide,by decide⟩ : ℚ) (⟨100663487,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_7_2v (by simp) n1075_7_2t7
private theorem n1075_7_3j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨100663487,209715200,by decide,by decide⟩ : ℚ) (⟨42467471,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_7_3v (by simp) n1075_7_3t7
private theorem n1075_6_1j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨339738911,707788800,by decide,by decide⟩ : ℚ) (⟨42467471,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1075_7_2j7 n1075_7_3j7
private theorem n1075_5_0j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨42467471,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1075_6_0j7 n1075_6_1j7
private theorem n1075_5_0j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨42467471,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1075_6_0j10 n1075_6_1j10
private theorem n1075_6_2j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨42467471,88473600,by decide,by decide⟩ : ℚ) (⟨12583007,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_6_2v (by simp) n1075_6_2t7
private theorem n1075_6_2j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨42467471,88473600,by decide,by decide⟩ : ℚ) (⟨12583007,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_6_2v (by simp) n1075_6_2t10
private theorem n1075_6_3j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12583007,26214400,by decide,by decide⟩ : ℚ) (⟨5308487,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_6_3v (by simp) n1075_6_3t7
private theorem n1075_6_3j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12583007,26214400,by decide,by decide⟩ : ℚ) (⟨5308487,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_6_3v (by simp) n1075_6_3t10
private theorem n1075_5_1j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨42467471,88473600,by decide,by decide⟩ : ℚ) (⟨5308487,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1075_6_2j7 n1075_6_3j7
private theorem n1075_5_1j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨42467471,88473600,by decide,by decide⟩ : ℚ) (⟨5308487,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1075_6_2j10 n1075_6_3j10
private theorem n1075_4_0j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨5308487,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1075_5_0j7 n1075_5_1j7
private theorem n1075_4_0j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨5308487,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1075_5_0j10 n1075_5_1j10
private theorem n1075_4_1j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨5308487,11059200,by decide,by decide⟩ : ℚ) (⟨663587,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_4_1v (by simp) n1075_4_1t8
private theorem n1075_5_2j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨5308487,11059200,by decide,by decide⟩ : ℚ) (⟨1572911,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_5_2v (by simp) n1075_5_2t7
private theorem n1075_5_2j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨5308487,11059200,by decide,by decide⟩ : ℚ) (⟨1572911,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_5_2v (by simp) n1075_5_2t10
private theorem n1075_5_3j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨1572911,3276800,by decide,by decide⟩ : ℚ) (⟨663587,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_5_3v (by simp) n1075_5_3t7
private theorem n1075_5_3j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨1572911,3276800,by decide,by decide⟩ : ℚ) (⟨663587,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_5_3v (by simp) n1075_5_3t10
private theorem n1075_4_1j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨5308487,11059200,by decide,by decide⟩ : ℚ) (⟨663587,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1075_5_2j7 n1075_5_3j7
private theorem n1075_4_1j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨5308487,11059200,by decide,by decide⟩ : ℚ) (⟨663587,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1075_5_2j10 n1075_5_3j10
private theorem n1075_3_0j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨663587,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1075_4_0j7 n1075_4_1j7
private theorem n1075_3_0j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨663587,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1075_4_0j8 n1075_4_1j8
private theorem n1075_3_0j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨663587,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1075_4_0j10 n1075_4_1j10
private theorem n1075_3_1j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨663587,1382400,by decide,by decide⟩ : ℚ) (⟨82961,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_3_1v (by simp) n1075_3_1t8
private theorem n1075_4_2j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨663587,1382400,by decide,by decide⟩ : ℚ) (⟨196631,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_4_2v (by simp) n1075_4_2t7
private theorem n1075_4_2j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨663587,1382400,by decide,by decide⟩ : ℚ) (⟨196631,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_4_2v (by simp) n1075_4_2t10
private theorem n1075_4_3j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨196631,409600,by decide,by decide⟩ : ℚ) (⟨82961,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_4_3v (by simp) n1075_4_3t7
private theorem n1075_4_3j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨196631,409600,by decide,by decide⟩ : ℚ) (⟨82961,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_4_3v (by simp) n1075_4_3t10
private theorem n1075_3_1j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨663587,1382400,by decide,by decide⟩ : ℚ) (⟨82961,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1075_4_2j7 n1075_4_3j7
private theorem n1075_3_1j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨663587,1382400,by decide,by decide⟩ : ℚ) (⟨82961,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1075_4_2j10 n1075_4_3j10
private theorem n1075_2_0j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨82961,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1075_3_0j7 n1075_3_1j7
private theorem n1075_2_0j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨82961,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1075_3_0j8 n1075_3_1j8
private theorem n1075_2_0j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨82961,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1075_3_0j10 n1075_3_1j10
private theorem n1075_2_1j5 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨82961,172800,by decide,by decide⟩ : ℚ) (⟨1297,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_2_1v (by simp) n1075_2_1t5
private theorem n1075_3_2j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨82961,172800,by decide,by decide⟩ : ℚ) (⟨24587,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_3_2v (by simp) n1075_3_2t7
private theorem n1075_3_2j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨82961,172800,by decide,by decide⟩ : ℚ) (⟨24587,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_3_2v (by simp) n1075_3_2t8
private theorem n1075_3_2j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨82961,172800,by decide,by decide⟩ : ℚ) (⟨24587,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_3_2v (by simp) n1075_3_2t10
private theorem n1075_3_3j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨24587,51200,by decide,by decide⟩ : ℚ) (⟨1297,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_3_3v (by simp) n1075_3_3t7
private theorem n1075_3_3j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨24587,51200,by decide,by decide⟩ : ℚ) (⟨1297,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_3_3v (by simp) n1075_3_3t8
private theorem n1075_3_3j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨24587,51200,by decide,by decide⟩ : ℚ) (⟨1297,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_3_3v (by simp) n1075_3_3t10
private theorem n1075_2_1j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨82961,172800,by decide,by decide⟩ : ℚ) (⟨1297,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1075_3_2j7 n1075_3_3j7
private theorem n1075_2_1j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨82961,172800,by decide,by decide⟩ : ℚ) (⟨1297,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1075_3_2j8 n1075_3_3j8
private theorem n1075_2_1j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨82961,172800,by decide,by decide⟩ : ℚ) (⟨1297,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1075_3_2j10 n1075_3_3j10
private theorem n1075_1_0j5 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨1297,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1075_2_0j5 n1075_2_1j5
private theorem n1075_1_0j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨1297,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1075_2_0j7 n1075_2_1j7
private theorem n1075_1_0j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨1297,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1075_2_0j8 n1075_2_1j8
private theorem n1075_1_0j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨1297,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1075_2_0j10 n1075_2_1j10
private theorem n1075_1_1j5 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨1297,2700,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_1_1v (by simp) n1075_1_1t5
private theorem n1075_1_1j6 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨1297,2700,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes96) n1075_1_1v (fun _ => activeSpan96) n1075_1_1t6
private theorem n1075_2_2j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨1297,2700,by decide,by decide⟩ : ℚ) (⟨3077,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_2_2v (by simp) n1075_2_2t7
private theorem n1075_2_2j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨1297,2700,by decide,by decide⟩ : ℚ) (⟨3077,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_2_2v (by simp) n1075_2_2t8
private theorem n1075_2_2j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨1297,2700,by decide,by decide⟩ : ℚ) (⟨3077,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_2_2v (by simp) n1075_2_2t10
private theorem n1075_3_6j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨3077,6400,by decide,by decide⟩ : ℚ) (⟨664973,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_3_6v (by simp) n1075_3_6t7
private theorem n1075_3_6j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨3077,6400,by decide,by decide⟩ : ℚ) (⟨664973,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_3_6v (by simp) n1075_3_6t8
private theorem n1075_3_6j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨3077,6400,by decide,by decide⟩ : ℚ) (⟨664973,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_3_6v (by simp) n1075_3_6t10
private theorem n1075_4_14j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨664973,1382400,by decide,by decide⟩ : ℚ) (⟨197083,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_4_14v (by simp) n1075_4_14t7
private theorem n1075_4_14j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨664973,1382400,by decide,by decide⟩ : ℚ) (⟨197083,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_4_14v (by simp) n1075_4_14t8
private theorem n1075_4_14j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨664973,1382400,by decide,by decide⟩ : ℚ) (⟨197083,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_4_14v (by simp) n1075_4_14t10
private theorem n1075_5_30j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨197083,409600,by decide,by decide⟩ : ℚ) (⟨42575921,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_5_30v (by simp) n1075_5_30t7
private theorem n1075_5_30j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨197083,409600,by decide,by decide⟩ : ℚ) (⟨42575921,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_5_30v (by simp) n1075_5_30t8
private theorem n1075_5_30j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨197083,409600,by decide,by decide⟩ : ℚ) (⟨42575921,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_5_30v (by simp) n1075_5_30t10
private theorem n1075_6_62j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨42575921,88473600,by decide,by decide⟩ : ℚ) (⟨12615987,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_6_62v (by simp) n1075_6_62t7
private theorem n1075_6_62j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨42575921,88473600,by decide,by decide⟩ : ℚ) (⟨12615987,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_6_62v (by simp) n1075_6_62t8
private theorem n1075_6_62j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨42575921,88473600,by decide,by decide⟩ : ℚ) (⟨12615987,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_6_62v (by simp) n1075_6_62t10
private theorem n1075_7_126j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12615987,26214400,by decide,by decide⟩ : ℚ) (⟨2725150913,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_7_126v (by simp) n1075_7_126t7
private theorem n1075_7_126j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12615987,26214400,by decide,by decide⟩ : ℚ) (⟨2725150913,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_7_126v (by simp) n1075_7_126t8
private theorem n1075_7_126j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12615987,26214400,by decide,by decide⟩ : ℚ) (⟨2725150913,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_7_126v (by simp) n1075_7_126t10
private theorem n1075_8_254j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨2725150913,5662310400,by decide,by decide⟩ : ℚ) (⟨807466643,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_8_254v (by simp) n1075_8_254t7
private theorem n1075_8_254j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨2725150913,5662310400,by decide,by decide⟩ : ℚ) (⟨807466643,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_8_254v (by simp) n1075_8_254t8
private theorem n1075_8_254j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨2725150913,5662310400,by decide,by decide⟩ : ℚ) (⟨807466643,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_8_254v (by simp) n1075_8_254t10
private theorem n1075_8_255j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨807466643,1677721600,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_8_255v (by simp) n1075_8_255t7
private theorem n1075_8_255j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨807466643,1677721600,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_8_255v (by simp) n1075_8_255t8
private theorem n1075_8_255j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨807466643,1677721600,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1075_8_255v (by simp) n1075_8_255t10
private theorem n1075_7_127j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨2725150913,5662310400,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1075_8_254j7 n1075_8_255j7
private theorem n1075_7_127j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨2725150913,5662310400,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1075_8_254j8 n1075_8_255j8
private theorem n1075_7_127j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨2725150913,5662310400,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1075_8_254j10 n1075_8_255j10
private theorem n1075_6_63j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12615987,26214400,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1075_7_126j7 n1075_7_127j7
private theorem n1075_6_63j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12615987,26214400,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1075_7_126j8 n1075_7_127j8
private theorem n1075_6_63j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12615987,26214400,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1075_7_126j10 n1075_7_127j10
private theorem n1075_5_31j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨42575921,88473600,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1075_6_62j7 n1075_6_63j7
private theorem n1075_5_31j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨42575921,88473600,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1075_6_62j8 n1075_6_63j8
private theorem n1075_5_31j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨42575921,88473600,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1075_6_62j10 n1075_6_63j10
private theorem n1075_4_15j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨197083,409600,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1075_5_30j7 n1075_5_31j7
private theorem n1075_4_15j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨197083,409600,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1075_5_30j8 n1075_5_31j8
private theorem n1075_4_15j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨197083,409600,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1075_5_30j10 n1075_5_31j10
private theorem n1075_3_7j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨664973,1382400,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1075_4_14j7 n1075_4_15j7
private theorem n1075_3_7j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨664973,1382400,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1075_4_14j8 n1075_4_15j8
private theorem n1075_3_7j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨664973,1382400,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1075_4_14j10 n1075_4_15j10
private theorem n1075_2_3j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨3077,6400,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1075_3_6j7 n1075_3_7j7
private theorem n1075_2_3j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨3077,6400,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1075_3_6j8 n1075_3_7j8
private theorem n1075_2_3j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨3077,6400,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1075_3_6j10 n1075_3_7j10
private theorem n1075_1_1j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨1297,2700,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1075_2_2j7 n1075_2_3j7
private theorem n1075_1_1j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨1297,2700,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1075_2_2j8 n1075_2_3j8
private theorem n1075_1_1j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨1297,2700,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1075_2_2j10 n1075_2_3j10
private theorem n1075_0_0j5 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1075_1_0j5 n1075_1_1j5
private theorem n1075_0_0j6 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1075_1_0j6 n1075_1_1j6
private theorem n1075_0_0j7 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1075_1_0j7 n1075_1_1j7
private theorem n1075_0_0j8 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1075_1_0j8 n1075_1_1j8
private theorem n1075_0_0j10 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1075_1_0j10 n1075_1_1j10
private theorem n1075_0_0j4 : SpanFeatureComponent (atomOwner ⟨1075,by decide⟩) 96 (⟨12,25,by decide,by decide⟩ : ℚ) (⟨2599,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion103.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1075_valid endpointValue1076_valid endpointPass1075_4
theorem atomReplay1075 : Numerics.SpanFeatureBounds (atomOwner ⟨1075,by decide⟩) (atomSpan ⟨1075,by decide⟩) (atomLeft ⟨1075,by decide⟩) (atomRight ⟨1075,by decide⟩) := by
  have hs : atomSpan ⟨1075,by decide⟩ = 96 := by decide +kernel
  have hl : atomLeft ⟨1075,by decide⟩ = (⟨12,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1075,by decide⟩ = (⟨2599,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1075_0_0j0
  · exact n1075_0_0j1
  · exact n1075_0_0j2
  · exact n1075_0_0j3
  · exact n1075_0_0j4
  · exact n1075_0_0j5
  · exact n1075_0_0j6
  · exact n1075_0_0j7
  · exact n1075_0_0j8
  · exact n1075_0_0j9
  · exact n1075_0_0j10
private theorem n1076_0_0j0 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_0_0v (by simp) n1076_0_0t0
private theorem n1076_0_0j1 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_0_0v (by simp) n1076_0_0t1
private theorem n1076_0_0j2 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_0_0v (by simp) n1076_0_0t2
private theorem n1076_0_0j3 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_0_0v (by simp) n1076_0_0t3
private theorem n1076_0_0j9 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_0_0v (by simp) n1076_0_0t9
private theorem n1076_2_0j6 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨83269,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes96) n1076_2_0v (fun _ => activeSpan96) n1076_2_0t6
private theorem n1076_3_0j5 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨24657,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_3_0v (by simp) n1076_3_0t5
private theorem n1076_8_0j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨21802385791,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_8_0v (by simp) n1076_8_0t7
private theorem n1076_8_0j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨21802385791,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_8_0v (by simp) n1076_8_0t8
private theorem n1076_8_0j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨21802385791,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_8_0v (by simp) n1076_8_0t10
private theorem n1076_8_1j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨21802385791,45298483200,by decide,by decide⟩ : ℚ) (⟨100938797,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_8_1v (by simp) n1076_8_1t7
private theorem n1076_8_1j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨21802385791,45298483200,by decide,by decide⟩ : ℚ) (⟨100938797,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_8_1v (by simp) n1076_8_1t8
private theorem n1076_8_1j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨21802385791,45298483200,by decide,by decide⟩ : ℚ) (⟨100938797,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_8_1v (by simp) n1076_8_1t10
private theorem n1076_7_0j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨100938797,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1076_8_0j7 n1076_8_1j7
private theorem n1076_7_0j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨100938797,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1076_8_0j8 n1076_8_1j8
private theorem n1076_7_0j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨100938797,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1076_8_0j10 n1076_8_1j10
private theorem n1076_7_1j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨100938797,209715200,by decide,by decide⟩ : ℚ) (⟨340680799,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_7_1v (by simp) n1076_7_1t7
private theorem n1076_7_1j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨100938797,209715200,by decide,by decide⟩ : ℚ) (⟨340680799,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_7_1v (by simp) n1076_7_1t8
private theorem n1076_7_1j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨100938797,209715200,by decide,by decide⟩ : ℚ) (⟨340680799,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_7_1v (by simp) n1076_7_1t10
private theorem n1076_6_0j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨340680799,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1076_7_0j7 n1076_7_1j7
private theorem n1076_6_0j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨340680799,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1076_7_0j8 n1076_7_1j8
private theorem n1076_6_0j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨340680799,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1076_7_0j10 n1076_7_1j10
private theorem n1076_6_1j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨340680799,707788800,by decide,by decide⟩ : ℚ) (⟨1577341,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_6_1v (by simp) n1076_6_1t7
private theorem n1076_6_1j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨340680799,707788800,by decide,by decide⟩ : ℚ) (⟨1577341,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_6_1v (by simp) n1076_6_1t8
private theorem n1076_6_1j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨340680799,707788800,by decide,by decide⟩ : ℚ) (⟨1577341,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_6_1v (by simp) n1076_6_1t10
private theorem n1076_5_0j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨1577341,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1076_6_0j7 n1076_6_1j7
private theorem n1076_5_0j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨1577341,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1076_6_0j8 n1076_6_1j8
private theorem n1076_5_0j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨1577341,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1076_6_0j10 n1076_6_1j10
private theorem n1076_5_1j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨1577341,3276800,by decide,by decide⟩ : ℚ) (⟨5324311,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_5_1v (by simp) n1076_5_1t7
private theorem n1076_5_1j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨1577341,3276800,by decide,by decide⟩ : ℚ) (⟨5324311,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_5_1v (by simp) n1076_5_1t8
private theorem n1076_5_1j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨1577341,3276800,by decide,by decide⟩ : ℚ) (⟨5324311,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_5_1v (by simp) n1076_5_1t10
private theorem n1076_4_0j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨5324311,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1076_5_0j7 n1076_5_1j7
private theorem n1076_4_0j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨5324311,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1076_5_0j8 n1076_5_1j8
private theorem n1076_4_0j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨5324311,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1076_5_0j10 n1076_5_1j10
private theorem n1076_4_1j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨5324311,11059200,by decide,by decide⟩ : ℚ) (⟨24657,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_4_1v (by simp) n1076_4_1t7
private theorem n1076_4_1j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨5324311,11059200,by decide,by decide⟩ : ℚ) (⟨24657,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_4_1v (by simp) n1076_4_1t8
private theorem n1076_4_1j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨5324311,11059200,by decide,by decide⟩ : ℚ) (⟨24657,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_4_1v (by simp) n1076_4_1t10
private theorem n1076_3_0j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨24657,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1076_4_0j7 n1076_4_1j7
private theorem n1076_3_0j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨24657,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1076_4_0j8 n1076_4_1j8
private theorem n1076_3_0j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨24657,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1076_4_0j10 n1076_4_1j10
private theorem n1076_3_1j5 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨24657,51200,by decide,by decide⟩ : ℚ) (⟨83269,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_3_1v (by simp) n1076_3_1t5
private theorem n1076_3_1j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨24657,51200,by decide,by decide⟩ : ℚ) (⟨83269,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_3_1v (by simp) n1076_3_1t7
private theorem n1076_3_1j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨24657,51200,by decide,by decide⟩ : ℚ) (⟨83269,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_3_1v (by simp) n1076_3_1t8
private theorem n1076_3_1j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨24657,51200,by decide,by decide⟩ : ℚ) (⟨83269,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_3_1v (by simp) n1076_3_1t10
private theorem n1076_2_0j5 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨83269,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1076_3_0j5 n1076_3_1j5
private theorem n1076_2_0j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨83269,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1076_3_0j7 n1076_3_1j7
private theorem n1076_2_0j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨83269,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1076_3_0j8 n1076_3_1j8
private theorem n1076_2_0j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨83269,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1076_3_0j10 n1076_3_1j10
private theorem n1076_2_1j5 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨83269,172800,by decide,by decide⟩ : ℚ) (⟨193,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_2_1v (by simp) n1076_2_1t5
private theorem n1076_2_1j6 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨83269,172800,by decide,by decide⟩ : ℚ) (⟨193,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes96) n1076_2_1v (fun _ => activeSpan96) n1076_2_1t6
private theorem n1076_2_1j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨83269,172800,by decide,by decide⟩ : ℚ) (⟨193,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_2_1v (by simp) n1076_2_1t7
private theorem n1076_2_1j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨83269,172800,by decide,by decide⟩ : ℚ) (⟨193,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_2_1v (by simp) n1076_2_1t8
private theorem n1076_2_1j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨83269,172800,by decide,by decide⟩ : ℚ) (⟨193,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_2_1v (by simp) n1076_2_1t10
private theorem n1076_1_0j5 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨193,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1076_2_0j5 n1076_2_1j5
private theorem n1076_1_0j6 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨193,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1076_2_0j6 n1076_2_1j6
private theorem n1076_1_0j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨193,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1076_2_0j7 n1076_2_1j7
private theorem n1076_1_0j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨193,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1076_2_0j8 n1076_2_1j8
private theorem n1076_1_0j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨193,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1076_2_0j10 n1076_2_1j10
private theorem n1076_1_1j5 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨193,400,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_1_1v (by simp) n1076_1_1t5
private theorem n1076_2_2j6 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨193,400,by decide,by decide⟩ : ℚ) (⟨83483,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes96) n1076_2_2v (fun _ => activeSpan96) n1076_2_2t6
private theorem n1076_2_2j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨193,400,by decide,by decide⟩ : ℚ) (⟨83483,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_2_2v (by simp) n1076_2_2t7
private theorem n1076_2_2j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨193,400,by decide,by decide⟩ : ℚ) (⟨83483,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_2_2v (by simp) n1076_2_2t8
private theorem n1076_2_2j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨193,400,by decide,by decide⟩ : ℚ) (⟨83483,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_2_2v (by simp) n1076_2_2t10
private theorem n1076_2_3j6 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨83483,172800,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes96) n1076_2_3v (fun _ => activeSpan96) n1076_2_3t6
private theorem n1076_3_6j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨83483,172800,by decide,by decide⟩ : ℚ) (⟨24751,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_3_6v (by simp) n1076_3_6t7
private theorem n1076_3_6j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨83483,172800,by decide,by decide⟩ : ℚ) (⟨24751,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_3_6v (by simp) n1076_3_6t8
private theorem n1076_3_6j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨83483,172800,by decide,by decide⟩ : ℚ) (⟨24751,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_3_6v (by simp) n1076_3_6t10
private theorem n1076_4_14j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨24751,51200,by decide,by decide⟩ : ℚ) (⟨5347817,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_4_14v (by simp) n1076_4_14t7
private theorem n1076_4_14j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨24751,51200,by decide,by decide⟩ : ℚ) (⟨5347817,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_4_14v (by simp) n1076_4_14t8
private theorem n1076_4_14j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨24751,51200,by decide,by decide⟩ : ℚ) (⟨5347817,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_4_14v (by simp) n1076_4_14t10
private theorem n1076_5_30j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨5347817,11059200,by decide,by decide⟩ : ℚ) (⟨1584771,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_5_30v (by simp) n1076_5_30t7
private theorem n1076_5_30j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨5347817,11059200,by decide,by decide⟩ : ℚ) (⟨1584771,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_5_30v (by simp) n1076_5_30t8
private theorem n1076_5_30j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨5347817,11059200,by decide,by decide⟩ : ℚ) (⟨1584771,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_5_30v (by simp) n1076_5_30t10
private theorem n1076_6_62j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨1584771,3276800,by decide,by decide⟩ : ℚ) (⟨342335393,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_6_62v (by simp) n1076_6_62t7
private theorem n1076_6_62j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨1584771,3276800,by decide,by decide⟩ : ℚ) (⟨342335393,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_6_62v (by simp) n1076_6_62t8
private theorem n1076_6_62j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨1584771,3276800,by decide,by decide⟩ : ℚ) (⟨342335393,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_6_62v (by simp) n1076_6_62t10
private theorem n1076_7_126j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨342335393,707788800,by decide,by decide⟩ : ℚ) (⟨101436371,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_7_126v (by simp) n1076_7_126t7
private theorem n1076_7_126j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨342335393,707788800,by decide,by decide⟩ : ℚ) (⟨101436371,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_7_126v (by simp) n1076_7_126t8
private theorem n1076_7_126j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨342335393,707788800,by decide,by decide⟩ : ℚ) (⟨101436371,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_7_126v (by simp) n1076_7_126t10
private theorem n1076_8_254j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨101436371,209715200,by decide,by decide⟩ : ℚ) (⟨21910650497,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_8_254v (by simp) n1076_8_254t7
private theorem n1076_8_254j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨101436371,209715200,by decide,by decide⟩ : ℚ) (⟨21910650497,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_8_254v (by simp) n1076_8_254t8
private theorem n1076_8_254j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨101436371,209715200,by decide,by decide⟩ : ℚ) (⟨21910650497,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_8_254v (by simp) n1076_8_254t10
private theorem n1076_8_255j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨21910650497,45298483200,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_8_255v (by simp) n1076_8_255t7
private theorem n1076_8_255j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨21910650497,45298483200,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_8_255v (by simp) n1076_8_255t8
private theorem n1076_8_255j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨21910650497,45298483200,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1076_8_255v (by simp) n1076_8_255t10
private theorem n1076_7_127j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨101436371,209715200,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1076_8_254j7 n1076_8_255j7
private theorem n1076_7_127j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨101436371,209715200,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1076_8_254j8 n1076_8_255j8
private theorem n1076_7_127j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨101436371,209715200,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1076_8_254j10 n1076_8_255j10
private theorem n1076_6_63j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨342335393,707788800,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1076_7_126j7 n1076_7_127j7
private theorem n1076_6_63j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨342335393,707788800,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1076_7_126j8 n1076_7_127j8
private theorem n1076_6_63j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨342335393,707788800,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1076_7_126j10 n1076_7_127j10
private theorem n1076_5_31j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨1584771,3276800,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1076_6_62j7 n1076_6_63j7
private theorem n1076_5_31j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨1584771,3276800,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1076_6_62j8 n1076_6_63j8
private theorem n1076_5_31j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨1584771,3276800,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1076_6_62j10 n1076_6_63j10
private theorem n1076_4_15j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨5347817,11059200,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1076_5_30j7 n1076_5_31j7
private theorem n1076_4_15j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨5347817,11059200,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1076_5_30j8 n1076_5_31j8
private theorem n1076_4_15j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨5347817,11059200,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1076_5_30j10 n1076_5_31j10
private theorem n1076_3_7j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨24751,51200,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1076_4_14j7 n1076_4_15j7
private theorem n1076_3_7j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨24751,51200,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1076_4_14j8 n1076_4_15j8
private theorem n1076_3_7j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨24751,51200,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1076_4_14j10 n1076_4_15j10
private theorem n1076_2_3j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨83483,172800,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1076_3_6j7 n1076_3_7j7
private theorem n1076_2_3j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨83483,172800,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1076_3_6j8 n1076_3_7j8
private theorem n1076_2_3j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨83483,172800,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1076_3_6j10 n1076_3_7j10
private theorem n1076_1_1j6 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨193,400,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1076_2_2j6 n1076_2_3j6
private theorem n1076_1_1j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨193,400,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1076_2_2j7 n1076_2_3j7
private theorem n1076_1_1j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨193,400,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1076_2_2j8 n1076_2_3j8
private theorem n1076_1_1j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨193,400,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1076_2_2j10 n1076_2_3j10
private theorem n1076_0_0j5 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1076_1_0j5 n1076_1_1j5
private theorem n1076_0_0j6 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1076_1_0j6 n1076_1_1j6
private theorem n1076_0_0j7 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1076_1_0j7 n1076_1_1j7
private theorem n1076_0_0j8 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1076_1_0j8 n1076_1_1j8
private theorem n1076_0_0j10 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1076_1_0j10 n1076_1_1j10
private theorem n1076_0_0j4 : SpanFeatureComponent (atomOwner ⟨1076,by decide⟩) 96 (⟨2599,5400,by decide,by decide⟩ : ℚ) (⟨653,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion103.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1076_valid endpointValue1077_valid endpointPass1076_4
theorem atomReplay1076 : Numerics.SpanFeatureBounds (atomOwner ⟨1076,by decide⟩) (atomSpan ⟨1076,by decide⟩) (atomLeft ⟨1076,by decide⟩) (atomRight ⟨1076,by decide⟩) := by
  have hs : atomSpan ⟨1076,by decide⟩ = 96 := by decide +kernel
  have hl : atomLeft ⟨1076,by decide⟩ = (⟨2599,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1076,by decide⟩ = (⟨653,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1076_0_0j0
  · exact n1076_0_0j1
  · exact n1076_0_0j2
  · exact n1076_0_0j3
  · exact n1076_0_0j4
  · exact n1076_0_0j5
  · exact n1076_0_0j6
  · exact n1076_0_0j7
  · exact n1076_0_0j8
  · exact n1076_0_0j9
  · exact n1076_0_0j10
private theorem n1077_0_0j0 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨97,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_0_0v (by simp) n1077_0_0t0
private theorem n1077_0_0j1 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨97,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_0_0v (by simp) n1077_0_0t1
private theorem n1077_0_0j2 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨97,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_0_0v (by simp) n1077_0_0t2
private theorem n1077_0_0j3 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨97,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_0_0v (by simp) n1077_0_0t3
private theorem n1077_0_0j9 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨97,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_0_0v (by simp) n1077_0_0t9
private theorem n1077_2_0j5 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨3099,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_2_0v (by simp) n1077_2_0t5
private theorem n1077_2_0j6 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨3099,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes96) n1077_2_0v (fun _ => activeSpan96) n1077_2_0t6
private theorem n1077_8_0j7 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨811534701,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_8_0v (by simp) n1077_8_0t7
private theorem n1077_8_0j8 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨811534701,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_8_0v (by simp) n1077_8_0t8
private theorem n1077_8_0j10 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨811534701,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_8_0v (by simp) n1077_8_0t10
private theorem n1077_8_1j7 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨811534701,1677721600,by decide,by decide⟩ : ℚ) (⟨2738978623,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_8_1v (by simp) n1077_8_1t7
private theorem n1077_8_1j8 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨811534701,1677721600,by decide,by decide⟩ : ℚ) (⟨2738978623,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_8_1v (by simp) n1077_8_1t8
private theorem n1077_8_1j10 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨811534701,1677721600,by decide,by decide⟩ : ℚ) (⟨2738978623,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_8_1v (by simp) n1077_8_1t10
private theorem n1077_7_0j7 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨2738978623,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1077_8_0j7 n1077_8_1j7
private theorem n1077_7_0j8 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨2738978623,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1077_8_0j8 n1077_8_1j8
private theorem n1077_7_0j10 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨2738978623,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1077_8_0j10 n1077_8_1j10
private theorem n1077_7_1j7 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨2738978623,5662310400,by decide,by decide⟩ : ℚ) (⟨12680909,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_7_1v (by simp) n1077_7_1t7
private theorem n1077_7_1j8 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨2738978623,5662310400,by decide,by decide⟩ : ℚ) (⟨12680909,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_7_1v (by simp) n1077_7_1t8
private theorem n1077_7_1j10 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨2738978623,5662310400,by decide,by decide⟩ : ℚ) (⟨12680909,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_7_1v (by simp) n1077_7_1t10
private theorem n1077_6_0j7 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨12680909,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1077_7_0j7 n1077_7_1j7
private theorem n1077_6_0j8 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨12680909,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1077_7_0j8 n1077_7_1j8
private theorem n1077_6_0j10 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨12680909,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1077_7_0j10 n1077_7_1j10
private theorem n1077_6_1j7 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨12680909,26214400,by decide,by decide⟩ : ℚ) (⟨42801103,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_6_1v (by simp) n1077_6_1t7
private theorem n1077_6_1j8 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨12680909,26214400,by decide,by decide⟩ : ℚ) (⟨42801103,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_6_1v (by simp) n1077_6_1t8
private theorem n1077_6_1j10 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨12680909,26214400,by decide,by decide⟩ : ℚ) (⟨42801103,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_6_1v (by simp) n1077_6_1t10
private theorem n1077_5_0j7 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨42801103,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1077_6_0j7 n1077_6_1j7
private theorem n1077_5_0j8 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨42801103,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1077_6_0j8 n1077_6_1j8
private theorem n1077_5_0j10 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨42801103,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1077_6_0j10 n1077_6_1j10
private theorem n1077_5_1j7 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨42801103,88473600,by decide,by decide⟩ : ℚ) (⟨198181,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_5_1v (by simp) n1077_5_1t7
private theorem n1077_5_1j8 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨42801103,88473600,by decide,by decide⟩ : ℚ) (⟨198181,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_5_1v (by simp) n1077_5_1t8
private theorem n1077_5_1j10 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨42801103,88473600,by decide,by decide⟩ : ℚ) (⟨198181,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_5_1v (by simp) n1077_5_1t10
private theorem n1077_4_0j7 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨198181,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1077_5_0j7 n1077_5_1j7
private theorem n1077_4_0j8 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨198181,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1077_5_0j8 n1077_5_1j8
private theorem n1077_4_0j10 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨198181,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1077_5_0j10 n1077_5_1j10
private theorem n1077_4_1j7 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨198181,409600,by decide,by decide⟩ : ℚ) (⟨669043,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_4_1v (by simp) n1077_4_1t7
private theorem n1077_4_1j8 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨198181,409600,by decide,by decide⟩ : ℚ) (⟨669043,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_4_1v (by simp) n1077_4_1t8
private theorem n1077_4_1j10 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨198181,409600,by decide,by decide⟩ : ℚ) (⟨669043,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_4_1v (by simp) n1077_4_1t10
private theorem n1077_3_0j7 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨669043,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1077_4_0j7 n1077_4_1j7
private theorem n1077_3_0j8 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨669043,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1077_4_0j8 n1077_4_1j8
private theorem n1077_3_0j10 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨669043,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1077_4_0j10 n1077_4_1j10
private theorem n1077_3_1j7 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨669043,1382400,by decide,by decide⟩ : ℚ) (⟨3099,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_3_1v (by simp) n1077_3_1t7
private theorem n1077_3_1j8 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨669043,1382400,by decide,by decide⟩ : ℚ) (⟨3099,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_3_1v (by simp) n1077_3_1t8
private theorem n1077_3_1j10 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨669043,1382400,by decide,by decide⟩ : ℚ) (⟨3099,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_3_1v (by simp) n1077_3_1t10
private theorem n1077_2_0j7 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨3099,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1077_3_0j7 n1077_3_1j7
private theorem n1077_2_0j8 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨3099,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1077_3_0j8 n1077_3_1j8
private theorem n1077_2_0j10 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨3099,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1077_3_0j10 n1077_3_1j10
private theorem n1077_2_1j5 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨3099,6400,by decide,by decide⟩ : ℚ) (⟨2617,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_2_1v (by simp) n1077_2_1t5
private theorem n1077_2_1j6 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨3099,6400,by decide,by decide⟩ : ℚ) (⟨2617,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes96) n1077_2_1v (fun _ => activeSpan96) n1077_2_1t6
private theorem n1077_2_1j7 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨3099,6400,by decide,by decide⟩ : ℚ) (⟨2617,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_2_1v (by simp) n1077_2_1t7
private theorem n1077_2_1j8 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨3099,6400,by decide,by decide⟩ : ℚ) (⟨2617,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_2_1v (by simp) n1077_2_1t8
private theorem n1077_2_1j10 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨3099,6400,by decide,by decide⟩ : ℚ) (⟨2617,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_2_1v (by simp) n1077_2_1t10
private theorem n1077_1_0j5 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨2617,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1077_2_0j5 n1077_2_1j5
private theorem n1077_1_0j6 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨2617,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1077_2_0j6 n1077_2_1j6
private theorem n1077_1_0j7 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨2617,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1077_2_0j7 n1077_2_1j7
private theorem n1077_1_0j8 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨2617,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1077_2_0j8 n1077_2_1j8
private theorem n1077_1_0j10 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨2617,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1077_2_0j10 n1077_2_1j10
private theorem n1077_1_1j5 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨2617,5400,by decide,by decide⟩ : ℚ) (⟨97,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_1_1v (by simp) n1077_1_1t5
private theorem n1077_1_1j6 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨2617,5400,by decide,by decide⟩ : ℚ) (⟨97,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes96) n1077_1_1v (fun _ => activeSpan96) n1077_1_1t6
private theorem n1077_1_1j7 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨2617,5400,by decide,by decide⟩ : ℚ) (⟨97,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_1_1v (by simp) n1077_1_1t7
private theorem n1077_1_1j8 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨2617,5400,by decide,by decide⟩ : ℚ) (⟨97,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_1_1v (by simp) n1077_1_1t8
private theorem n1077_1_1j10 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨2617,5400,by decide,by decide⟩ : ℚ) (⟨97,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1077_1_1v (by simp) n1077_1_1t10
private theorem n1077_0_0j5 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨97,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1077_1_0j5 n1077_1_1j5
private theorem n1077_0_0j6 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨97,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1077_1_0j6 n1077_1_1j6
private theorem n1077_0_0j7 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨97,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1077_1_0j7 n1077_1_1j7
private theorem n1077_0_0j8 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨97,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1077_1_0j8 n1077_1_1j8
private theorem n1077_0_0j10 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨97,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1077_1_0j10 n1077_1_1j10
private theorem n1077_0_0j4 : SpanFeatureComponent (atomOwner ⟨1077,by decide⟩) 96 (⟨653,1350,by decide,by decide⟩ : ℚ) (⟨97,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion103.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1077_valid endpointValue1078_valid endpointPass1077_4
theorem atomReplay1077 : Numerics.SpanFeatureBounds (atomOwner ⟨1077,by decide⟩) (atomSpan ⟨1077,by decide⟩) (atomLeft ⟨1077,by decide⟩) (atomRight ⟨1077,by decide⟩) := by
  have hs : atomSpan ⟨1077,by decide⟩ = 96 := by decide +kernel
  have hl : atomLeft ⟨1077,by decide⟩ = (⟨653,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1077,by decide⟩ = (⟨97,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1077_0_0j0
  · exact n1077_0_0j1
  · exact n1077_0_0j2
  · exact n1077_0_0j3
  · exact n1077_0_0j4
  · exact n1077_0_0j5
  · exact n1077_0_0j6
  · exact n1077_0_0j7
  · exact n1077_0_0j8
  · exact n1077_0_0j9
  · exact n1077_0_0j10
private theorem n1078_0_0j0 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨97,200,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_0_0v (by simp) n1078_0_0t0
private theorem n1078_0_0j1 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨97,200,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_0_0v (by simp) n1078_0_0t1
private theorem n1078_0_0j2 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨97,200,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_0_0v (by simp) n1078_0_0t2
private theorem n1078_0_0j3 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨97,200,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_0_0v (by simp) n1078_0_0t3
private theorem n1078_0_0j5 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨97,200,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_0_0v (by simp) n1078_0_0t5
private theorem n1078_0_0j6 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨97,200,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes97) n1078_0_0v (fun _ => activeSpan97) n1078_0_0t6
private theorem n1078_0_0j9 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨97,200,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_0_0v (by simp) n1078_0_0t9
private theorem n1078_1_0j7 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨97,200,by decide,by decide⟩ : ℚ) (⟨2621,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_1_0v (by simp) n1078_1_0t7
private theorem n1078_1_0j8 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨97,200,by decide,by decide⟩ : ℚ) (⟨2621,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_1_0v (by simp) n1078_1_0t8
private theorem n1078_1_0j10 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨97,200,by decide,by decide⟩ : ℚ) (⟨2621,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_1_0v (by simp) n1078_1_0t10
private theorem n1078_2_2j7 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨2621,5400,by decide,by decide⟩ : ℚ) (⟨3109,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_2_2v (by simp) n1078_2_2t7
private theorem n1078_2_2j8 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨2621,5400,by decide,by decide⟩ : ℚ) (⟨3109,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_2_2v (by simp) n1078_2_2t8
private theorem n1078_2_2j10 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨2621,5400,by decide,by decide⟩ : ℚ) (⟨3109,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_2_2v (by simp) n1078_2_2t10
private theorem n1078_3_6j7 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨3109,6400,by decide,by decide⟩ : ℚ) (⟨134377,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_3_6v (by simp) n1078_3_6t7
private theorem n1078_3_6j8 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨3109,6400,by decide,by decide⟩ : ℚ) (⟨134377,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_3_6v (by simp) n1078_3_6t8
private theorem n1078_3_6j10 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨3109,6400,by decide,by decide⟩ : ℚ) (⟨134377,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_3_6v (by simp) n1078_3_6t10
private theorem n1078_4_14j7 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨134377,276480,by decide,by decide⟩ : ℚ) (⟨199131,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_4_14v (by simp) n1078_4_14t7
private theorem n1078_4_14j8 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨134377,276480,by decide,by decide⟩ : ℚ) (⟨199131,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_4_14v (by simp) n1078_4_14t8
private theorem n1078_4_14j10 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨134377,276480,by decide,by decide⟩ : ℚ) (⟨199131,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_4_14v (by simp) n1078_4_14t10
private theorem n1078_5_30j7 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨199131,409600,by decide,by decide⟩ : ℚ) (⟨43018289,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_5_30v (by simp) n1078_5_30t7
private theorem n1078_5_30j8 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨199131,409600,by decide,by decide⟩ : ℚ) (⟨43018289,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_5_30v (by simp) n1078_5_30t8
private theorem n1078_5_30j10 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨199131,409600,by decide,by decide⟩ : ℚ) (⟨43018289,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_5_30v (by simp) n1078_5_30t10
private theorem n1078_6_62j7 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨43018289,88473600,by decide,by decide⟩ : ℚ) (⟨12747059,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_6_62v (by simp) n1078_6_62t7
private theorem n1078_6_62j8 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨43018289,88473600,by decide,by decide⟩ : ℚ) (⟨12747059,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_6_62v (by simp) n1078_6_62t8
private theorem n1078_6_62j10 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨43018289,88473600,by decide,by decide⟩ : ℚ) (⟨12747059,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_6_62v (by simp) n1078_6_62t10
private theorem n1078_7_126j7 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨12747059,26214400,by decide,by decide⟩ : ℚ) (⟨550692493,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_7_126v (by simp) n1078_7_126t7
private theorem n1078_7_126j8 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨12747059,26214400,by decide,by decide⟩ : ℚ) (⟨550692493,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_7_126v (by simp) n1078_7_126t8
private theorem n1078_7_126j10 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨12747059,26214400,by decide,by decide⟩ : ℚ) (⟨550692493,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_7_126v (by simp) n1078_7_126t10
private theorem n1078_8_254j7 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨550692493,1132462080,by decide,by decide⟩ : ℚ) (⟨815855251,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_8_254v (by simp) n1078_8_254t7
private theorem n1078_8_254j8 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨550692493,1132462080,by decide,by decide⟩ : ℚ) (⟨815855251,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_8_254v (by simp) n1078_8_254t8
private theorem n1078_8_254j10 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨550692493,1132462080,by decide,by decide⟩ : ℚ) (⟨815855251,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_8_254v (by simp) n1078_8_254t10
private theorem n1078_8_255j7 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨815855251,1677721600,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_8_255v (by simp) n1078_8_255t7
private theorem n1078_8_255j8 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨815855251,1677721600,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_8_255v (by simp) n1078_8_255t8
private theorem n1078_8_255j10 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨815855251,1677721600,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1078_8_255v (by simp) n1078_8_255t10
private theorem n1078_7_127j7 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨550692493,1132462080,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1078_8_254j7 n1078_8_255j7
private theorem n1078_7_127j8 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨550692493,1132462080,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1078_8_254j8 n1078_8_255j8
private theorem n1078_7_127j10 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨550692493,1132462080,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1078_8_254j10 n1078_8_255j10
private theorem n1078_6_63j7 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨12747059,26214400,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1078_7_126j7 n1078_7_127j7
private theorem n1078_6_63j8 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨12747059,26214400,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1078_7_126j8 n1078_7_127j8
private theorem n1078_6_63j10 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨12747059,26214400,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1078_7_126j10 n1078_7_127j10
private theorem n1078_5_31j7 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨43018289,88473600,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1078_6_62j7 n1078_6_63j7
private theorem n1078_5_31j8 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨43018289,88473600,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1078_6_62j8 n1078_6_63j8
private theorem n1078_5_31j10 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨43018289,88473600,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1078_6_62j10 n1078_6_63j10
private theorem n1078_4_15j7 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨199131,409600,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1078_5_30j7 n1078_5_31j7
private theorem n1078_4_15j8 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨199131,409600,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1078_5_30j8 n1078_5_31j8
private theorem n1078_4_15j10 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨199131,409600,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1078_5_30j10 n1078_5_31j10
private theorem n1078_3_7j7 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨134377,276480,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1078_4_14j7 n1078_4_15j7
private theorem n1078_3_7j8 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨134377,276480,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1078_4_14j8 n1078_4_15j8
private theorem n1078_3_7j10 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨134377,276480,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1078_4_14j10 n1078_4_15j10
private theorem n1078_2_3j7 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨3109,6400,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1078_3_6j7 n1078_3_7j7
private theorem n1078_2_3j8 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨3109,6400,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1078_3_6j8 n1078_3_7j8
private theorem n1078_2_3j10 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨3109,6400,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1078_3_6j10 n1078_3_7j10
private theorem n1078_1_1j7 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨2621,5400,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1078_2_2j7 n1078_2_3j7
private theorem n1078_1_1j8 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨2621,5400,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1078_2_2j8 n1078_2_3j8
private theorem n1078_1_1j10 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨2621,5400,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1078_2_2j10 n1078_2_3j10
private theorem n1078_0_0j7 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨97,200,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1078_1_0j7 n1078_1_1j7
private theorem n1078_0_0j8 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨97,200,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1078_1_0j8 n1078_1_1j8
private theorem n1078_0_0j10 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨97,200,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1078_1_0j10 n1078_1_1j10
private theorem n1078_0_0j4 : SpanFeatureComponent (atomOwner ⟨1078,by decide⟩) 97 (⟨97,200,by decide,by decide⟩ : ℚ) (⟨1313,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion104.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1078_valid endpointValue1079_valid endpointPass1078_4
theorem atomReplay1078 : Numerics.SpanFeatureBounds (atomOwner ⟨1078,by decide⟩) (atomSpan ⟨1078,by decide⟩) (atomLeft ⟨1078,by decide⟩) (atomRight ⟨1078,by decide⟩) := by
  have hs : atomSpan ⟨1078,by decide⟩ = 97 := by decide +kernel
  have hl : atomLeft ⟨1078,by decide⟩ = (⟨97,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1078,by decide⟩ = (⟨1313,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1078_0_0j0
  · exact n1078_0_0j1
  · exact n1078_0_0j2
  · exact n1078_0_0j3
  · exact n1078_0_0j4
  · exact n1078_0_0j5
  · exact n1078_0_0j6
  · exact n1078_0_0j7
  · exact n1078_0_0j8
  · exact n1078_0_0j9
  · exact n1078_0_0j10
private theorem n1079_0_0j0 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_0_0v (by simp) n1079_0_0t0
private theorem n1079_0_0j1 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_0_0v (by simp) n1079_0_0t1
private theorem n1079_0_0j2 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_0_0v (by simp) n1079_0_0t2
private theorem n1079_0_0j3 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_0_0v (by simp) n1079_0_0t3
private theorem n1079_0_0j9 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_0_0v (by simp) n1079_0_0t9
private theorem n1079_2_0j6 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨84133,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes97) n1079_2_0v (fun _ => activeSpan97) n1079_2_0t6
private theorem n1079_3_0j5 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨24913,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_3_0v (by simp) n1079_3_0t5
private theorem n1079_8_0j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨22028878207,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_8_0v (by simp) n1079_8_0t7
private theorem n1079_8_0j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨22028878207,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_8_0v (by simp) n1079_8_0t8
private theorem n1079_8_0j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨22028878207,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_8_0v (by simp) n1079_8_0t10
private theorem n1079_8_1j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨22028878207,45298483200,by decide,by decide⟩ : ℚ) (⟨101987373,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_8_1v (by simp) n1079_8_1t7
private theorem n1079_8_1j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨22028878207,45298483200,by decide,by decide⟩ : ℚ) (⟨101987373,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_8_1v (by simp) n1079_8_1t8
private theorem n1079_8_1j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨22028878207,45298483200,by decide,by decide⟩ : ℚ) (⟨101987373,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_8_1v (by simp) n1079_8_1t10
private theorem n1079_7_0j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨101987373,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1079_8_0j7 n1079_8_1j7
private theorem n1079_7_0j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨101987373,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1079_8_0j8 n1079_8_1j8
private theorem n1079_7_0j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨101987373,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1079_8_0j10 n1079_8_1j10
private theorem n1079_7_1j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨101987373,209715200,by decide,by decide⟩ : ℚ) (⟨344219743,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_7_1v (by simp) n1079_7_1t7
private theorem n1079_7_1j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨101987373,209715200,by decide,by decide⟩ : ℚ) (⟨344219743,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_7_1v (by simp) n1079_7_1t8
private theorem n1079_7_1j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨101987373,209715200,by decide,by decide⟩ : ℚ) (⟨344219743,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_7_1v (by simp) n1079_7_1t10
private theorem n1079_6_0j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨344219743,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1079_7_0j7 n1079_7_1j7
private theorem n1079_6_0j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨344219743,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1079_7_0j8 n1079_7_1j8
private theorem n1079_6_0j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨344219743,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1079_7_0j10 n1079_7_1j10
private theorem n1079_6_1j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨344219743,707788800,by decide,by decide⟩ : ℚ) (⟨63749,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_6_1v (by simp) n1079_6_1t7
private theorem n1079_6_1j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨344219743,707788800,by decide,by decide⟩ : ℚ) (⟨63749,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_6_1v (by simp) n1079_6_1t8
private theorem n1079_6_1j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨344219743,707788800,by decide,by decide⟩ : ℚ) (⟨63749,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_6_1v (by simp) n1079_6_1t10
private theorem n1079_5_0j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨63749,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1079_6_0j7 n1079_6_1j7
private theorem n1079_5_0j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨63749,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1079_6_0j8 n1079_6_1j8
private theorem n1079_5_0j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨63749,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1079_6_0j10 n1079_6_1j10
private theorem n1079_5_1j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨63749,131072,by decide,by decide⟩ : ℚ) (⟨5379607,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_5_1v (by simp) n1079_5_1t7
private theorem n1079_5_1j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨63749,131072,by decide,by decide⟩ : ℚ) (⟨5379607,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_5_1v (by simp) n1079_5_1t8
private theorem n1079_5_1j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨63749,131072,by decide,by decide⟩ : ℚ) (⟨5379607,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_5_1v (by simp) n1079_5_1t10
private theorem n1079_4_0j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨5379607,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1079_5_0j7 n1079_5_1j7
private theorem n1079_4_0j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨5379607,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1079_5_0j8 n1079_5_1j8
private theorem n1079_4_0j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨5379607,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1079_5_0j10 n1079_5_1j10
private theorem n1079_4_1j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨5379607,11059200,by decide,by decide⟩ : ℚ) (⟨24913,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_4_1v (by simp) n1079_4_1t7
private theorem n1079_4_1j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨5379607,11059200,by decide,by decide⟩ : ℚ) (⟨24913,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_4_1v (by simp) n1079_4_1t8
private theorem n1079_4_1j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨5379607,11059200,by decide,by decide⟩ : ℚ) (⟨24913,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_4_1v (by simp) n1079_4_1t10
private theorem n1079_3_0j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨24913,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1079_4_0j7 n1079_4_1j7
private theorem n1079_3_0j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨24913,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1079_4_0j8 n1079_4_1j8
private theorem n1079_3_0j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨24913,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1079_4_0j10 n1079_4_1j10
private theorem n1079_3_1j5 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨24913,51200,by decide,by decide⟩ : ℚ) (⟨84133,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_3_1v (by simp) n1079_3_1t5
private theorem n1079_3_1j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨24913,51200,by decide,by decide⟩ : ℚ) (⟨84133,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_3_1v (by simp) n1079_3_1t7
private theorem n1079_3_1j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨24913,51200,by decide,by decide⟩ : ℚ) (⟨84133,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_3_1v (by simp) n1079_3_1t8
private theorem n1079_3_1j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨24913,51200,by decide,by decide⟩ : ℚ) (⟨84133,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_3_1v (by simp) n1079_3_1t10
private theorem n1079_2_0j5 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨84133,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1079_3_0j5 n1079_3_1j5
private theorem n1079_2_0j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨84133,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1079_3_0j7 n1079_3_1j7
private theorem n1079_2_0j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨84133,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1079_3_0j8 n1079_3_1j8
private theorem n1079_2_0j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨84133,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1079_3_0j10 n1079_3_1j10
private theorem n1079_2_1j5 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨84133,172800,by decide,by decide⟩ : ℚ) (⟨39,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_2_1v (by simp) n1079_2_1t5
private theorem n1079_2_1j6 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨84133,172800,by decide,by decide⟩ : ℚ) (⟨39,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes97) n1079_2_1v (fun _ => activeSpan97) n1079_2_1t6
private theorem n1079_2_1j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨84133,172800,by decide,by decide⟩ : ℚ) (⟨39,80,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_2_1v (by simp) n1079_2_1t7
private theorem n1079_2_1j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨84133,172800,by decide,by decide⟩ : ℚ) (⟨39,80,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_2_1v (by simp) n1079_2_1t8
private theorem n1079_2_1j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨84133,172800,by decide,by decide⟩ : ℚ) (⟨39,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_2_1v (by simp) n1079_2_1t10
private theorem n1079_1_0j5 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨39,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1079_2_0j5 n1079_2_1j5
private theorem n1079_1_0j6 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨39,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1079_2_0j6 n1079_2_1j6
private theorem n1079_1_0j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨39,80,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1079_2_0j7 n1079_2_1j7
private theorem n1079_1_0j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨39,80,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1079_2_0j8 n1079_2_1j8
private theorem n1079_1_0j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨39,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1079_2_0j10 n1079_2_1j10
private theorem n1079_1_1j5 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨39,80,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_1_1v (by simp) n1079_1_1t5
private theorem n1079_1_1j6 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨39,80,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes97) n1079_1_1v (fun _ => activeSpan97) n1079_1_1t6
private theorem n1079_2_2j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨39,80,by decide,by decide⟩ : ℚ) (⟨84347,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_2_2v (by simp) n1079_2_2t7
private theorem n1079_2_2j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨39,80,by decide,by decide⟩ : ℚ) (⟨84347,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_2_2v (by simp) n1079_2_2t8
private theorem n1079_2_2j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨39,80,by decide,by decide⟩ : ℚ) (⟨84347,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_2_2v (by simp) n1079_2_2t10
private theorem n1079_3_6j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨84347,172800,by decide,by decide⟩ : ℚ) (⟨25007,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_3_6v (by simp) n1079_3_6t7
private theorem n1079_3_6j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨84347,172800,by decide,by decide⟩ : ℚ) (⟨25007,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_3_6v (by simp) n1079_3_6t8
private theorem n1079_3_6j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨84347,172800,by decide,by decide⟩ : ℚ) (⟨25007,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_3_6v (by simp) n1079_3_6t10
private theorem n1079_4_14j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨25007,51200,by decide,by decide⟩ : ℚ) (⟨5403113,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_4_14v (by simp) n1079_4_14t7
private theorem n1079_4_14j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨25007,51200,by decide,by decide⟩ : ℚ) (⟨5403113,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_4_14v (by simp) n1079_4_14t8
private theorem n1079_4_14j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨25007,51200,by decide,by decide⟩ : ℚ) (⟨5403113,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_4_14v (by simp) n1079_4_14t10
private theorem n1079_5_30j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨5403113,11059200,by decide,by decide⟩ : ℚ) (⟨320231,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_5_30v (by simp) n1079_5_30t7
private theorem n1079_5_30j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨5403113,11059200,by decide,by decide⟩ : ℚ) (⟨320231,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_5_30v (by simp) n1079_5_30t8
private theorem n1079_5_30j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨5403113,11059200,by decide,by decide⟩ : ℚ) (⟨320231,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_5_30v (by simp) n1079_5_30t10
private theorem n1079_6_62j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨320231,655360,by decide,by decide⟩ : ℚ) (⟨345874337,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_6_62v (by simp) n1079_6_62t7
private theorem n1079_6_62j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨320231,655360,by decide,by decide⟩ : ℚ) (⟨345874337,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_6_62v (by simp) n1079_6_62t8
private theorem n1079_6_62j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨320231,655360,by decide,by decide⟩ : ℚ) (⟨345874337,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_6_62v (by simp) n1079_6_62t10
private theorem n1079_7_126j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨345874337,707788800,by decide,by decide⟩ : ℚ) (⟨102484947,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_7_126v (by simp) n1079_7_126t7
private theorem n1079_7_126j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨345874337,707788800,by decide,by decide⟩ : ℚ) (⟨102484947,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_7_126v (by simp) n1079_7_126t8
private theorem n1079_7_126j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨345874337,707788800,by decide,by decide⟩ : ℚ) (⟨102484947,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_7_126v (by simp) n1079_7_126t10
private theorem n1079_8_254j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨102484947,209715200,by decide,by decide⟩ : ℚ) (⟨22137142913,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_8_254v (by simp) n1079_8_254t7
private theorem n1079_8_254j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨102484947,209715200,by decide,by decide⟩ : ℚ) (⟨22137142913,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_8_254v (by simp) n1079_8_254t8
private theorem n1079_8_254j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨102484947,209715200,by decide,by decide⟩ : ℚ) (⟨22137142913,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_8_254v (by simp) n1079_8_254t10
private theorem n1079_8_255j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨22137142913,45298483200,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_8_255v (by simp) n1079_8_255t7
private theorem n1079_8_255j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨22137142913,45298483200,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_8_255v (by simp) n1079_8_255t8
private theorem n1079_8_255j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨22137142913,45298483200,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1079_8_255v (by simp) n1079_8_255t10
private theorem n1079_7_127j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨102484947,209715200,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1079_8_254j7 n1079_8_255j7
private theorem n1079_7_127j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨102484947,209715200,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1079_8_254j8 n1079_8_255j8
private theorem n1079_7_127j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨102484947,209715200,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1079_8_254j10 n1079_8_255j10
private theorem n1079_6_63j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨345874337,707788800,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1079_7_126j7 n1079_7_127j7
private theorem n1079_6_63j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨345874337,707788800,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1079_7_126j8 n1079_7_127j8
private theorem n1079_6_63j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨345874337,707788800,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1079_7_126j10 n1079_7_127j10
private theorem n1079_5_31j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨320231,655360,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1079_6_62j7 n1079_6_63j7
private theorem n1079_5_31j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨320231,655360,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1079_6_62j8 n1079_6_63j8
private theorem n1079_5_31j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨320231,655360,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1079_6_62j10 n1079_6_63j10
private theorem n1079_4_15j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨5403113,11059200,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1079_5_30j7 n1079_5_31j7
private theorem n1079_4_15j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨5403113,11059200,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1079_5_30j8 n1079_5_31j8
private theorem n1079_4_15j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨5403113,11059200,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1079_5_30j10 n1079_5_31j10
private theorem n1079_3_7j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨25007,51200,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1079_4_14j7 n1079_4_15j7
private theorem n1079_3_7j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨25007,51200,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1079_4_14j8 n1079_4_15j8
private theorem n1079_3_7j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨25007,51200,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1079_4_14j10 n1079_4_15j10
private theorem n1079_2_3j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨84347,172800,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1079_3_6j7 n1079_3_7j7
private theorem n1079_2_3j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨84347,172800,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1079_3_6j8 n1079_3_7j8
private theorem n1079_2_3j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨84347,172800,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1079_3_6j10 n1079_3_7j10
private theorem n1079_1_1j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨39,80,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1079_2_2j7 n1079_2_3j7
private theorem n1079_1_1j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨39,80,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1079_2_2j8 n1079_2_3j8
private theorem n1079_1_1j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨39,80,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1079_2_2j10 n1079_2_3j10
private theorem n1079_0_0j5 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1079_1_0j5 n1079_1_1j5
private theorem n1079_0_0j6 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1079_1_0j6 n1079_1_1j6
private theorem n1079_0_0j7 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1079_1_0j7 n1079_1_1j7
private theorem n1079_0_0j8 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1079_1_0j8 n1079_1_1j8
private theorem n1079_0_0j10 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1079_1_0j10 n1079_1_1j10
private theorem n1079_0_0j4 : SpanFeatureComponent (atomOwner ⟨1079,by decide⟩) 97 (⟨1313,2700,by decide,by decide⟩ : ℚ) (⟨2639,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion104.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1079_valid endpointValue1080_valid endpointPass1079_4
theorem atomReplay1079 : Numerics.SpanFeatureBounds (atomOwner ⟨1079,by decide⟩) (atomSpan ⟨1079,by decide⟩) (atomLeft ⟨1079,by decide⟩) (atomRight ⟨1079,by decide⟩) := by
  have hs : atomSpan ⟨1079,by decide⟩ = 97 := by decide +kernel
  have hl : atomLeft ⟨1079,by decide⟩ = (⟨1313,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1079,by decide⟩ = (⟨2639,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1079_0_0j0
  · exact n1079_0_0j1
  · exact n1079_0_0j2
  · exact n1079_0_0j3
  · exact n1079_0_0j4
  · exact n1079_0_0j5
  · exact n1079_0_0j6
  · exact n1079_0_0j7
  · exact n1079_0_0j8
  · exact n1079_0_0j9
  · exact n1079_0_0j10
private theorem n1080_0_0j0 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_0_0v (by simp) n1080_0_0t0
private theorem n1080_0_0j1 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_0_0v (by simp) n1080_0_0t1
private theorem n1080_0_0j2 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_0_0v (by simp) n1080_0_0t2
private theorem n1080_0_0j3 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_0_0v (by simp) n1080_0_0t3
private theorem n1080_0_0j9 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_0_0v (by simp) n1080_0_0t9
private theorem n1080_2_0j6 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨3131,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes97) n1080_2_0v (fun _ => activeSpan97) n1080_2_0t6
private theorem n1080_3_0j5 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨135191,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_3_0v (by simp) n1080_3_0t5
private theorem n1080_7_0j8 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨110691607,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_7_0v (by simp) n1080_7_0t8
private theorem n1080_8_0j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨819923309,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_8_0v (by simp) n1080_8_0t7
private theorem n1080_8_0j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨819923309,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_8_0v (by simp) n1080_8_0t10
private theorem n1080_8_1j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨819923309,1677721600,by decide,by decide⟩ : ℚ) (⟨110691607,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_8_1v (by simp) n1080_8_1t7
private theorem n1080_8_1j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨819923309,1677721600,by decide,by decide⟩ : ℚ) (⟨110691607,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_8_1v (by simp) n1080_8_1t10
private theorem n1080_7_0j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨110691607,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1080_8_0j7 n1080_8_1j7
private theorem n1080_7_0j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨110691607,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1080_8_0j10 n1080_8_1j10
private theorem n1080_7_1j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨110691607,226492416,by decide,by decide⟩ : ℚ) (⟨12811981,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_7_1v (by simp) n1080_7_1t7
private theorem n1080_7_1j8 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨110691607,226492416,by decide,by decide⟩ : ℚ) (⟨12811981,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_7_1v (by simp) n1080_7_1t8
private theorem n1080_7_1j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨110691607,226492416,by decide,by decide⟩ : ℚ) (⟨12811981,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_7_1v (by simp) n1080_7_1t10
private theorem n1080_6_0j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨12811981,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1080_7_0j7 n1080_7_1j7
private theorem n1080_6_0j8 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨12811981,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1080_7_0j8 n1080_7_1j8
private theorem n1080_6_0j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨12811981,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1080_7_0j10 n1080_7_1j10
private theorem n1080_6_1j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨12811981,26214400,by decide,by decide⟩ : ℚ) (⟨43243471,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_6_1v (by simp) n1080_6_1t7
private theorem n1080_6_1j8 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨12811981,26214400,by decide,by decide⟩ : ℚ) (⟨43243471,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_6_1v (by simp) n1080_6_1t8
private theorem n1080_6_1j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨12811981,26214400,by decide,by decide⟩ : ℚ) (⟨43243471,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_6_1v (by simp) n1080_6_1t10
private theorem n1080_5_0j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨43243471,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1080_6_0j7 n1080_6_1j7
private theorem n1080_5_0j8 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨43243471,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1080_6_0j8 n1080_6_1j8
private theorem n1080_5_0j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨43243471,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1080_6_0j10 n1080_6_1j10
private theorem n1080_5_1j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨43243471,88473600,by decide,by decide⟩ : ℚ) (⟨200229,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_5_1v (by simp) n1080_5_1t7
private theorem n1080_5_1j8 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨43243471,88473600,by decide,by decide⟩ : ℚ) (⟨200229,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_5_1v (by simp) n1080_5_1t8
private theorem n1080_5_1j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨43243471,88473600,by decide,by decide⟩ : ℚ) (⟨200229,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_5_1v (by simp) n1080_5_1t10
private theorem n1080_4_0j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨200229,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1080_5_0j7 n1080_5_1j7
private theorem n1080_4_0j8 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨200229,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1080_5_0j8 n1080_5_1j8
private theorem n1080_4_0j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨200229,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1080_5_0j10 n1080_5_1j10
private theorem n1080_4_1j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨200229,409600,by decide,by decide⟩ : ℚ) (⟨135191,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_4_1v (by simp) n1080_4_1t7
private theorem n1080_4_1j8 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨200229,409600,by decide,by decide⟩ : ℚ) (⟨135191,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_4_1v (by simp) n1080_4_1t8
private theorem n1080_4_1j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨200229,409600,by decide,by decide⟩ : ℚ) (⟨135191,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_4_1v (by simp) n1080_4_1t10
private theorem n1080_3_0j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨135191,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1080_4_0j7 n1080_4_1j7
private theorem n1080_3_0j8 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨135191,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1080_4_0j8 n1080_4_1j8
private theorem n1080_3_0j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨135191,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1080_4_0j10 n1080_4_1j10
private theorem n1080_3_1j5 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨135191,276480,by decide,by decide⟩ : ℚ) (⟨3131,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_3_1v (by simp) n1080_3_1t5
private theorem n1080_3_1j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨135191,276480,by decide,by decide⟩ : ℚ) (⟨3131,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_3_1v (by simp) n1080_3_1t7
private theorem n1080_3_1j8 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨135191,276480,by decide,by decide⟩ : ℚ) (⟨3131,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_3_1v (by simp) n1080_3_1t8
private theorem n1080_3_1j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨135191,276480,by decide,by decide⟩ : ℚ) (⟨3131,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_3_1v (by simp) n1080_3_1t10
private theorem n1080_2_0j5 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨3131,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1080_3_0j5 n1080_3_1j5
private theorem n1080_2_0j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨3131,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1080_3_0j7 n1080_3_1j7
private theorem n1080_2_0j8 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨3131,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1080_3_0j8 n1080_3_1j8
private theorem n1080_2_0j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨3131,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1080_3_0j10 n1080_3_1j10
private theorem n1080_2_1j5 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨3131,6400,by decide,by decide⟩ : ℚ) (⟨661,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_2_1v (by simp) n1080_2_1t5
private theorem n1080_2_1j6 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨3131,6400,by decide,by decide⟩ : ℚ) (⟨661,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes97) n1080_2_1v (fun _ => activeSpan97) n1080_2_1t6
private theorem n1080_2_1j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨3131,6400,by decide,by decide⟩ : ℚ) (⟨661,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_2_1v (by simp) n1080_2_1t7
private theorem n1080_2_1j8 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨3131,6400,by decide,by decide⟩ : ℚ) (⟨661,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_2_1v (by simp) n1080_2_1t8
private theorem n1080_2_1j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨3131,6400,by decide,by decide⟩ : ℚ) (⟨661,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_2_1v (by simp) n1080_2_1t10
private theorem n1080_1_0j5 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨661,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1080_2_0j5 n1080_2_1j5
private theorem n1080_1_0j6 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨661,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1080_2_0j6 n1080_2_1j6
private theorem n1080_1_0j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨661,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1080_2_0j7 n1080_2_1j7
private theorem n1080_1_0j8 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨661,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1080_2_0j8 n1080_2_1j8
private theorem n1080_1_0j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨661,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1080_2_0j10 n1080_2_1j10
private theorem n1080_1_1j5 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨661,1350,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_1_1v (by simp) n1080_1_1t5
private theorem n1080_1_1j6 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨661,1350,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes97) n1080_1_1v (fun _ => activeSpan97) n1080_1_1t6
private theorem n1080_2_2j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨661,1350,by decide,by decide⟩ : ℚ) (⟨16931,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_2_2v (by simp) n1080_2_2t7
private theorem n1080_2_2j8 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨661,1350,by decide,by decide⟩ : ℚ) (⟨16931,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_2_2v (by simp) n1080_2_2t8
private theorem n1080_2_2j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨661,1350,by decide,by decide⟩ : ℚ) (⟨16931,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_2_2v (by simp) n1080_2_2t10
private theorem n1080_3_6j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨16931,34560,by decide,by decide⟩ : ℚ) (⟨677341,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_3_6v (by simp) n1080_3_6t7
private theorem n1080_3_6j8 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨16931,34560,by decide,by decide⟩ : ℚ) (⟨677341,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_3_6v (by simp) n1080_3_6t8
private theorem n1080_3_6j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨16931,34560,by decide,by decide⟩ : ℚ) (⟨677341,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_3_6v (by simp) n1080_3_6t10
private theorem n1080_4_14j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨677341,1382400,by decide,by decide⟩ : ℚ) (⟨5418937,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_4_14v (by simp) n1080_4_14t7
private theorem n1080_4_14j8 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨677341,1382400,by decide,by decide⟩ : ℚ) (⟨5418937,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_4_14v (by simp) n1080_4_14t8
private theorem n1080_4_14j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨677341,1382400,by decide,by decide⟩ : ℚ) (⟨5418937,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_4_14v (by simp) n1080_4_14t10
private theorem n1080_4_15j8 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨5418937,11059200,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_4_15v (by simp) n1080_4_15t8
private theorem n1080_5_30j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨5418937,11059200,by decide,by decide⟩ : ℚ) (⟨43351921,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_5_30v (by simp) n1080_5_30t7
private theorem n1080_5_30j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨5418937,11059200,by decide,by decide⟩ : ℚ) (⟨43351921,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_5_30v (by simp) n1080_5_30t10
private theorem n1080_6_62j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨43351921,88473600,by decide,by decide⟩ : ℚ) (⟨13872649,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_6_62v (by simp) n1080_6_62t7
private theorem n1080_6_62j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨43351921,88473600,by decide,by decide⟩ : ℚ) (⟨13872649,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_6_62v (by simp) n1080_6_62t10
private theorem n1080_6_63j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨13872649,28311552,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_6_63v (by simp) n1080_6_63t7
private theorem n1080_6_63j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨13872649,28311552,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1080_6_63v (by simp) n1080_6_63t10
private theorem n1080_5_31j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨43351921,88473600,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1080_6_62j7 n1080_6_63j7
private theorem n1080_5_31j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨43351921,88473600,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1080_6_62j10 n1080_6_63j10
private theorem n1080_4_15j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨5418937,11059200,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1080_5_30j7 n1080_5_31j7
private theorem n1080_4_15j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨5418937,11059200,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1080_5_30j10 n1080_5_31j10
private theorem n1080_3_7j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨677341,1382400,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1080_4_14j7 n1080_4_15j7
private theorem n1080_3_7j8 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨677341,1382400,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1080_4_14j8 n1080_4_15j8
private theorem n1080_3_7j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨677341,1382400,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1080_4_14j10 n1080_4_15j10
private theorem n1080_2_3j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨16931,34560,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1080_3_6j7 n1080_3_7j7
private theorem n1080_2_3j8 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨16931,34560,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1080_3_6j8 n1080_3_7j8
private theorem n1080_2_3j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨16931,34560,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1080_3_6j10 n1080_3_7j10
private theorem n1080_1_1j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨661,1350,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1080_2_2j7 n1080_2_3j7
private theorem n1080_1_1j8 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨661,1350,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1080_2_2j8 n1080_2_3j8
private theorem n1080_1_1j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨661,1350,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1080_2_2j10 n1080_2_3j10
private theorem n1080_0_0j5 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1080_1_0j5 n1080_1_1j5
private theorem n1080_0_0j6 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1080_1_0j6 n1080_1_1j6
private theorem n1080_0_0j7 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1080_1_0j7 n1080_1_1j7
private theorem n1080_0_0j8 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1080_1_0j8 n1080_1_1j8
private theorem n1080_0_0j10 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1080_1_0j10 n1080_1_1j10
private theorem n1080_0_0j4 : SpanFeatureComponent (atomOwner ⟨1080,by decide⟩) 97 (⟨2639,5400,by decide,by decide⟩ : ℚ) (⟨49,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion104.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1080_valid endpointValue1081_valid endpointPass1080_4
theorem atomReplay1080 : Numerics.SpanFeatureBounds (atomOwner ⟨1080,by decide⟩) (atomSpan ⟨1080,by decide⟩) (atomLeft ⟨1080,by decide⟩) (atomRight ⟨1080,by decide⟩) := by
  have hs : atomSpan ⟨1080,by decide⟩ = 97 := by decide +kernel
  have hl : atomLeft ⟨1080,by decide⟩ = (⟨2639,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1080,by decide⟩ = (⟨49,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1080_0_0j0
  · exact n1080_0_0j1
  · exact n1080_0_0j2
  · exact n1080_0_0j3
  · exact n1080_0_0j4
  · exact n1080_0_0j5
  · exact n1080_0_0j6
  · exact n1080_0_0j7
  · exact n1080_0_0j8
  · exact n1080_0_0j9
  · exact n1080_0_0j10
private theorem n1081_0_0j0 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_0_0v (by simp) n1081_0_0t0
private theorem n1081_0_0j1 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_0_0v (by simp) n1081_0_0t1
private theorem n1081_0_0j2 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_0_0v (by simp) n1081_0_0t2
private theorem n1081_0_0j3 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_0_0v (by simp) n1081_0_0t3
private theorem n1081_0_0j9 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_0_0v (by simp) n1081_0_0t9
private theorem n1081_1_0j6 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨331,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes98) n1081_1_0v (fun _ => activeSpan98) n1081_1_0t6
private theorem n1081_2_0j5 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨84689,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_2_0v (by simp) n1081_2_0t5
private theorem n1081_6_0j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨346816799,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_6_0v (by simp) n1081_6_0t8
private theorem n1081_7_0j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨2774532671,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_7_0v (by simp) n1081_7_0t7
private theorem n1081_8_0j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨22196257919,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_8_0v (by simp) n1081_8_0t10
private theorem n1081_8_1j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨22196257919,45298483200,by decide,by decide⟩ : ℚ) (⟨2774532671,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_8_1v (by simp) n1081_8_1t10
private theorem n1081_7_0j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨2774532671,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1081_8_0j10 n1081_8_1j10
private theorem n1081_7_1j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨2774532671,5662310400,by decide,by decide⟩ : ℚ) (⟨346816799,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_7_1v (by simp) n1081_7_1t7
private theorem n1081_7_1j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨2774532671,5662310400,by decide,by decide⟩ : ℚ) (⟨346816799,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_7_1v (by simp) n1081_7_1t10
private theorem n1081_6_0j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨346816799,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1081_7_0j7 n1081_7_1j7
private theorem n1081_6_0j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨346816799,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1081_7_0j10 n1081_7_1j10
private theorem n1081_6_1j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨346816799,707788800,by decide,by decide⟩ : ℚ) (⟨43352207,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_6_1v (by simp) n1081_6_1t7
private theorem n1081_6_1j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨346816799,707788800,by decide,by decide⟩ : ℚ) (⟨43352207,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_6_1v (by simp) n1081_6_1t8
private theorem n1081_6_1j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨346816799,707788800,by decide,by decide⟩ : ℚ) (⟨43352207,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_6_1v (by simp) n1081_6_1t10
private theorem n1081_5_0j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨43352207,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1081_6_0j7 n1081_6_1j7
private theorem n1081_5_0j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨43352207,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1081_6_0j8 n1081_6_1j8
private theorem n1081_5_0j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨43352207,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1081_6_0j10 n1081_6_1j10
private theorem n1081_5_1j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨43352207,88473600,by decide,by decide⟩ : ℚ) (⟨5419079,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_5_1v (by simp) n1081_5_1t7
private theorem n1081_5_1j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨43352207,88473600,by decide,by decide⟩ : ℚ) (⟨5419079,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_5_1v (by simp) n1081_5_1t8
private theorem n1081_5_1j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨43352207,88473600,by decide,by decide⟩ : ℚ) (⟨5419079,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_5_1v (by simp) n1081_5_1t10
private theorem n1081_4_0j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨5419079,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1081_5_0j7 n1081_5_1j7
private theorem n1081_4_0j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨5419079,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1081_5_0j8 n1081_5_1j8
private theorem n1081_4_0j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨5419079,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1081_5_0j10 n1081_5_1j10
private theorem n1081_4_1j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨5419079,11059200,by decide,by decide⟩ : ℚ) (⟨677411,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_4_1v (by simp) n1081_4_1t7
private theorem n1081_4_1j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨5419079,11059200,by decide,by decide⟩ : ℚ) (⟨677411,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_4_1v (by simp) n1081_4_1t8
private theorem n1081_4_1j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨5419079,11059200,by decide,by decide⟩ : ℚ) (⟨677411,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_4_1v (by simp) n1081_4_1t10
private theorem n1081_3_0j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨677411,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1081_4_0j7 n1081_4_1j7
private theorem n1081_3_0j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨677411,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1081_4_0j8 n1081_4_1j8
private theorem n1081_3_0j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨677411,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1081_4_0j10 n1081_4_1j10
private theorem n1081_3_1j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨677411,1382400,by decide,by decide⟩ : ℚ) (⟨84689,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_3_1v (by simp) n1081_3_1t7
private theorem n1081_3_1j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨677411,1382400,by decide,by decide⟩ : ℚ) (⟨84689,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_3_1v (by simp) n1081_3_1t8
private theorem n1081_3_1j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨677411,1382400,by decide,by decide⟩ : ℚ) (⟨84689,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_3_1v (by simp) n1081_3_1t10
private theorem n1081_2_0j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨84689,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1081_3_0j7 n1081_3_1j7
private theorem n1081_2_0j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨84689,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1081_3_0j8 n1081_3_1j8
private theorem n1081_2_0j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨84689,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1081_3_0j10 n1081_3_1j10
private theorem n1081_2_1j5 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨84689,172800,by decide,by decide⟩ : ℚ) (⟨331,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_2_1v (by simp) n1081_2_1t5
private theorem n1081_2_1j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨84689,172800,by decide,by decide⟩ : ℚ) (⟨331,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_2_1v (by simp) n1081_2_1t7
private theorem n1081_2_1j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨84689,172800,by decide,by decide⟩ : ℚ) (⟨331,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_2_1v (by simp) n1081_2_1t8
private theorem n1081_2_1j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨84689,172800,by decide,by decide⟩ : ℚ) (⟨331,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_2_1v (by simp) n1081_2_1t10
private theorem n1081_1_0j5 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨331,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1081_2_0j5 n1081_2_1j5
private theorem n1081_1_0j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨331,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1081_2_0j7 n1081_2_1j7
private theorem n1081_1_0j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨331,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1081_2_0j8 n1081_2_1j8
private theorem n1081_1_0j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨331,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1081_2_0j10 n1081_2_1j10
private theorem n1081_1_1j5 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨331,675,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_1_1v (by simp) n1081_1_1t5
private theorem n1081_1_1j6 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨331,675,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes98) n1081_1_1v (fun _ => activeSpan98) n1081_1_1t6
private theorem n1081_2_2j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨331,675,by decide,by decide⟩ : ℚ) (⟨3141,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_2_2v (by simp) n1081_2_2t7
private theorem n1081_2_2j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨331,675,by decide,by decide⟩ : ℚ) (⟨3141,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_2_2v (by simp) n1081_2_2t8
private theorem n1081_2_2j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨331,675,by decide,by decide⟩ : ℚ) (⟨3141,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_2_2v (by simp) n1081_2_2t10
private theorem n1081_3_6j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨3141,6400,by decide,by decide⟩ : ℚ) (⟨678797,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_3_6v (by simp) n1081_3_6t7
private theorem n1081_3_6j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨3141,6400,by decide,by decide⟩ : ℚ) (⟨678797,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_3_6v (by simp) n1081_3_6t8
private theorem n1081_3_6j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨3141,6400,by decide,by decide⟩ : ℚ) (⟨678797,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_3_6v (by simp) n1081_3_6t10
private theorem n1081_4_14j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨678797,1382400,by decide,by decide⟩ : ℚ) (⟨201179,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_4_14v (by simp) n1081_4_14t7
private theorem n1081_4_14j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨678797,1382400,by decide,by decide⟩ : ℚ) (⟨201179,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_4_14v (by simp) n1081_4_14t8
private theorem n1081_4_14j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨678797,1382400,by decide,by decide⟩ : ℚ) (⟨201179,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_4_14v (by simp) n1081_4_14t10
private theorem n1081_5_30j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨201179,409600,by decide,by decide⟩ : ℚ) (⟨43460657,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_5_30v (by simp) n1081_5_30t7
private theorem n1081_5_30j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨201179,409600,by decide,by decide⟩ : ℚ) (⟨43460657,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_5_30v (by simp) n1081_5_30t8
private theorem n1081_5_30j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨201179,409600,by decide,by decide⟩ : ℚ) (⟨43460657,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_5_30v (by simp) n1081_5_30t10
private theorem n1081_6_62j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨43460657,88473600,by decide,by decide⟩ : ℚ) (⟨12878131,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_6_62v (by simp) n1081_6_62t7
private theorem n1081_6_62j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨43460657,88473600,by decide,by decide⟩ : ℚ) (⟨12878131,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_6_62v (by simp) n1081_6_62t8
private theorem n1081_6_62j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨43460657,88473600,by decide,by decide⟩ : ℚ) (⟨12878131,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_6_62v (by simp) n1081_6_62t10
private theorem n1081_7_126j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨12878131,26214400,by decide,by decide⟩ : ℚ) (⟨2781774017,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_7_126v (by simp) n1081_7_126t7
private theorem n1081_7_126j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨12878131,26214400,by decide,by decide⟩ : ℚ) (⟨2781774017,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_7_126v (by simp) n1081_7_126t8
private theorem n1081_7_126j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨12878131,26214400,by decide,by decide⟩ : ℚ) (⟨2781774017,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_7_126v (by simp) n1081_7_126t10
private theorem n1081_7_127j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨2781774017,5662310400,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_7_127v (by simp) n1081_7_127t8
private theorem n1081_8_254j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨2781774017,5662310400,by decide,by decide⟩ : ℚ) (⟨824243859,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_8_254v (by simp) n1081_8_254t7
private theorem n1081_8_254j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨2781774017,5662310400,by decide,by decide⟩ : ℚ) (⟨824243859,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_8_254v (by simp) n1081_8_254t10
private theorem n1081_8_255j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨824243859,1677721600,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_8_255v (by simp) n1081_8_255t7
private theorem n1081_8_255j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨824243859,1677721600,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1081_8_255v (by simp) n1081_8_255t10
private theorem n1081_7_127j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨2781774017,5662310400,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1081_8_254j7 n1081_8_255j7
private theorem n1081_7_127j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨2781774017,5662310400,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1081_8_254j10 n1081_8_255j10
private theorem n1081_6_63j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨12878131,26214400,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1081_7_126j7 n1081_7_127j7
private theorem n1081_6_63j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨12878131,26214400,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1081_7_126j8 n1081_7_127j8
private theorem n1081_6_63j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨12878131,26214400,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1081_7_126j10 n1081_7_127j10
private theorem n1081_5_31j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨43460657,88473600,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1081_6_62j7 n1081_6_63j7
private theorem n1081_5_31j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨43460657,88473600,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1081_6_62j8 n1081_6_63j8
private theorem n1081_5_31j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨43460657,88473600,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1081_6_62j10 n1081_6_63j10
private theorem n1081_4_15j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨201179,409600,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1081_5_30j7 n1081_5_31j7
private theorem n1081_4_15j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨201179,409600,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1081_5_30j8 n1081_5_31j8
private theorem n1081_4_15j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨201179,409600,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1081_5_30j10 n1081_5_31j10
private theorem n1081_3_7j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨678797,1382400,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1081_4_14j7 n1081_4_15j7
private theorem n1081_3_7j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨678797,1382400,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1081_4_14j8 n1081_4_15j8
private theorem n1081_3_7j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨678797,1382400,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1081_4_14j10 n1081_4_15j10
private theorem n1081_2_3j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨3141,6400,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1081_3_6j7 n1081_3_7j7
private theorem n1081_2_3j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨3141,6400,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1081_3_6j8 n1081_3_7j8
private theorem n1081_2_3j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨3141,6400,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1081_3_6j10 n1081_3_7j10
private theorem n1081_1_1j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨331,675,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1081_2_2j7 n1081_2_3j7
private theorem n1081_1_1j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨331,675,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1081_2_2j8 n1081_2_3j8
private theorem n1081_1_1j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨331,675,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1081_2_2j10 n1081_2_3j10
private theorem n1081_0_0j5 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1081_1_0j5 n1081_1_1j5
private theorem n1081_0_0j6 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1081_1_0j6 n1081_1_1j6
private theorem n1081_0_0j7 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1081_1_0j7 n1081_1_1j7
private theorem n1081_0_0j8 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1081_1_0j8 n1081_1_1j8
private theorem n1081_0_0j10 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1081_1_0j10 n1081_1_1j10
private theorem n1081_0_0j4 : SpanFeatureComponent (atomOwner ⟨1081,by decide⟩) 98 (⟨49,100,by decide,by decide⟩ : ℚ) (⟨2653,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion105.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1081_valid endpointValue1082_valid endpointPass1081_4
theorem atomReplay1081 : Numerics.SpanFeatureBounds (atomOwner ⟨1081,by decide⟩) (atomSpan ⟨1081,by decide⟩) (atomLeft ⟨1081,by decide⟩) (atomRight ⟨1081,by decide⟩) := by
  have hs : atomSpan ⟨1081,by decide⟩ = 98 := by decide +kernel
  have hl : atomLeft ⟨1081,by decide⟩ = (⟨49,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1081,by decide⟩ = (⟨2653,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1081_0_0j0
  · exact n1081_0_0j1
  · exact n1081_0_0j2
  · exact n1081_0_0j3
  · exact n1081_0_0j4
  · exact n1081_0_0j5
  · exact n1081_0_0j6
  · exact n1081_0_0j7
  · exact n1081_0_0j8
  · exact n1081_0_0j9
  · exact n1081_0_0j10
private theorem n1082_0_0j0 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_0_0v (by simp) n1082_0_0t0
private theorem n1082_0_0j1 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_0_0v (by simp) n1082_0_0t1
private theorem n1082_0_0j2 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_0_0v (by simp) n1082_0_0t2
private theorem n1082_0_0j3 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_0_0v (by simp) n1082_0_0t3
private theorem n1082_0_0j9 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_0_0v (by simp) n1082_0_0t9
private theorem n1082_2_0j6 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨84997,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes98) n1082_2_0v (fun _ => activeSpan98) n1082_2_0t6
private theorem n1082_3_0j5 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨25169,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_3_0v (by simp) n1082_3_0t5
private theorem n1082_7_0j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨103035949,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_7_0v (by simp) n1082_7_0t8
private theorem n1082_8_0j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨22255370623,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_8_0v (by simp) n1082_8_0t7
private theorem n1082_8_0j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨22255370623,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_8_0v (by simp) n1082_8_0t10
private theorem n1082_8_1j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨22255370623,45298483200,by decide,by decide⟩ : ℚ) (⟨103035949,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_8_1v (by simp) n1082_8_1t7
private theorem n1082_8_1j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨22255370623,45298483200,by decide,by decide⟩ : ℚ) (⟨103035949,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_8_1v (by simp) n1082_8_1t10
private theorem n1082_7_0j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨103035949,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1082_8_0j7 n1082_8_1j7
private theorem n1082_7_0j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨103035949,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1082_8_0j10 n1082_8_1j10
private theorem n1082_7_1j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨103035949,209715200,by decide,by decide⟩ : ℚ) (⟨347758687,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_7_1v (by simp) n1082_7_1t7
private theorem n1082_7_1j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨103035949,209715200,by decide,by decide⟩ : ℚ) (⟨347758687,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_7_1v (by simp) n1082_7_1t8
private theorem n1082_7_1j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨103035949,209715200,by decide,by decide⟩ : ℚ) (⟨347758687,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_7_1v (by simp) n1082_7_1t10
private theorem n1082_6_0j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨347758687,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1082_7_0j7 n1082_7_1j7
private theorem n1082_6_0j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨347758687,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1082_7_0j8 n1082_7_1j8
private theorem n1082_6_0j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨347758687,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1082_7_0j10 n1082_7_1j10
private theorem n1082_6_1j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨347758687,707788800,by decide,by decide⟩ : ℚ) (⟨1610109,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_6_1v (by simp) n1082_6_1t7
private theorem n1082_6_1j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨347758687,707788800,by decide,by decide⟩ : ℚ) (⟨1610109,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_6_1v (by simp) n1082_6_1t8
private theorem n1082_6_1j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨347758687,707788800,by decide,by decide⟩ : ℚ) (⟨1610109,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_6_1v (by simp) n1082_6_1t10
private theorem n1082_5_0j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨1610109,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1082_6_0j7 n1082_6_1j7
private theorem n1082_5_0j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨1610109,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1082_6_0j8 n1082_6_1j8
private theorem n1082_5_0j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨1610109,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1082_6_0j10 n1082_6_1j10
private theorem n1082_5_1j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨1610109,3276800,by decide,by decide⟩ : ℚ) (⟨5434903,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_5_1v (by simp) n1082_5_1t7
private theorem n1082_5_1j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨1610109,3276800,by decide,by decide⟩ : ℚ) (⟨5434903,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_5_1v (by simp) n1082_5_1t8
private theorem n1082_5_1j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨1610109,3276800,by decide,by decide⟩ : ℚ) (⟨5434903,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_5_1v (by simp) n1082_5_1t10
private theorem n1082_4_0j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨5434903,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1082_5_0j7 n1082_5_1j7
private theorem n1082_4_0j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨5434903,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1082_5_0j8 n1082_5_1j8
private theorem n1082_4_0j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨5434903,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1082_5_0j10 n1082_5_1j10
private theorem n1082_4_1j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨5434903,11059200,by decide,by decide⟩ : ℚ) (⟨25169,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_4_1v (by simp) n1082_4_1t7
private theorem n1082_4_1j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨5434903,11059200,by decide,by decide⟩ : ℚ) (⟨25169,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_4_1v (by simp) n1082_4_1t8
private theorem n1082_4_1j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨5434903,11059200,by decide,by decide⟩ : ℚ) (⟨25169,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_4_1v (by simp) n1082_4_1t10
private theorem n1082_3_0j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨25169,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1082_4_0j7 n1082_4_1j7
private theorem n1082_3_0j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨25169,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1082_4_0j8 n1082_4_1j8
private theorem n1082_3_0j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨25169,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1082_4_0j10 n1082_4_1j10
private theorem n1082_3_1j5 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨25169,51200,by decide,by decide⟩ : ℚ) (⟨84997,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_3_1v (by simp) n1082_3_1t5
private theorem n1082_3_1j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨25169,51200,by decide,by decide⟩ : ℚ) (⟨84997,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_3_1v (by simp) n1082_3_1t7
private theorem n1082_3_1j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨25169,51200,by decide,by decide⟩ : ℚ) (⟨84997,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_3_1v (by simp) n1082_3_1t8
private theorem n1082_3_1j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨25169,51200,by decide,by decide⟩ : ℚ) (⟨84997,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_3_1v (by simp) n1082_3_1t10
private theorem n1082_2_0j5 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨84997,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1082_3_0j5 n1082_3_1j5
private theorem n1082_2_0j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨84997,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1082_3_0j7 n1082_3_1j7
private theorem n1082_2_0j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨84997,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1082_3_0j8 n1082_3_1j8
private theorem n1082_2_0j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨84997,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1082_3_0j10 n1082_3_1j10
private theorem n1082_2_1j5 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨84997,172800,by decide,by decide⟩ : ℚ) (⟨197,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_2_1v (by simp) n1082_2_1t5
private theorem n1082_2_1j6 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨84997,172800,by decide,by decide⟩ : ℚ) (⟨197,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes98) n1082_2_1v (fun _ => activeSpan98) n1082_2_1t6
private theorem n1082_2_1j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨84997,172800,by decide,by decide⟩ : ℚ) (⟨197,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_2_1v (by simp) n1082_2_1t7
private theorem n1082_2_1j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨84997,172800,by decide,by decide⟩ : ℚ) (⟨197,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_2_1v (by simp) n1082_2_1t8
private theorem n1082_2_1j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨84997,172800,by decide,by decide⟩ : ℚ) (⟨197,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_2_1v (by simp) n1082_2_1t10
private theorem n1082_1_0j5 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨197,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1082_2_0j5 n1082_2_1j5
private theorem n1082_1_0j6 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨197,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1082_2_0j6 n1082_2_1j6
private theorem n1082_1_0j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨197,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1082_2_0j7 n1082_2_1j7
private theorem n1082_1_0j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨197,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1082_2_0j8 n1082_2_1j8
private theorem n1082_1_0j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨197,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1082_2_0j10 n1082_2_1j10
private theorem n1082_1_1j5 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨197,400,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_1_1v (by simp) n1082_1_1t5
private theorem n1082_2_2j6 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨197,400,by decide,by decide⟩ : ℚ) (⟨85211,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes98) n1082_2_2v (fun _ => activeSpan98) n1082_2_2t6
private theorem n1082_2_2j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨197,400,by decide,by decide⟩ : ℚ) (⟨85211,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_2_2v (by simp) n1082_2_2t7
private theorem n1082_2_2j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨197,400,by decide,by decide⟩ : ℚ) (⟨85211,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_2_2v (by simp) n1082_2_2t8
private theorem n1082_2_2j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨197,400,by decide,by decide⟩ : ℚ) (⟨85211,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_2_2v (by simp) n1082_2_2t10
private theorem n1082_2_3j6 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨85211,172800,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes98) n1082_2_3v (fun _ => activeSpan98) n1082_2_3t6
private theorem n1082_3_6j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨85211,172800,by decide,by decide⟩ : ℚ) (⟨25263,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_3_6v (by simp) n1082_3_6t7
private theorem n1082_3_6j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨85211,172800,by decide,by decide⟩ : ℚ) (⟨25263,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_3_6v (by simp) n1082_3_6t8
private theorem n1082_3_6j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨85211,172800,by decide,by decide⟩ : ℚ) (⟨25263,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_3_6v (by simp) n1082_3_6t10
private theorem n1082_4_14j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨25263,51200,by decide,by decide⟩ : ℚ) (⟨5458409,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_4_14v (by simp) n1082_4_14t7
private theorem n1082_4_14j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨25263,51200,by decide,by decide⟩ : ℚ) (⟨5458409,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_4_14v (by simp) n1082_4_14t8
private theorem n1082_4_14j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨25263,51200,by decide,by decide⟩ : ℚ) (⟨5458409,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_4_14v (by simp) n1082_4_14t10
private theorem n1082_5_30j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨5458409,11059200,by decide,by decide⟩ : ℚ) (⟨1617539,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_5_30v (by simp) n1082_5_30t7
private theorem n1082_5_30j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨5458409,11059200,by decide,by decide⟩ : ℚ) (⟨1617539,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_5_30v (by simp) n1082_5_30t8
private theorem n1082_5_30j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨5458409,11059200,by decide,by decide⟩ : ℚ) (⟨1617539,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_5_30v (by simp) n1082_5_30t10
private theorem n1082_6_62j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨1617539,3276800,by decide,by decide⟩ : ℚ) (⟨349413281,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_6_62v (by simp) n1082_6_62t7
private theorem n1082_6_62j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨1617539,3276800,by decide,by decide⟩ : ℚ) (⟨349413281,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_6_62v (by simp) n1082_6_62t8
private theorem n1082_6_62j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨1617539,3276800,by decide,by decide⟩ : ℚ) (⟨349413281,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_6_62v (by simp) n1082_6_62t10
private theorem n1082_7_126j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨349413281,707788800,by decide,by decide⟩ : ℚ) (⟨103533523,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_7_126v (by simp) n1082_7_126t7
private theorem n1082_7_126j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨349413281,707788800,by decide,by decide⟩ : ℚ) (⟨103533523,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_7_126v (by simp) n1082_7_126t8
private theorem n1082_7_126j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨349413281,707788800,by decide,by decide⟩ : ℚ) (⟨103533523,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_7_126v (by simp) n1082_7_126t10
private theorem n1082_7_127j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨103533523,209715200,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_7_127v (by simp) n1082_7_127t8
private theorem n1082_8_254j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨103533523,209715200,by decide,by decide⟩ : ℚ) (⟨22363635329,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_8_254v (by simp) n1082_8_254t7
private theorem n1082_8_254j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨103533523,209715200,by decide,by decide⟩ : ℚ) (⟨22363635329,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_8_254v (by simp) n1082_8_254t10
private theorem n1082_8_255j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨22363635329,45298483200,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_8_255v (by simp) n1082_8_255t7
private theorem n1082_8_255j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨22363635329,45298483200,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1082_8_255v (by simp) n1082_8_255t10
private theorem n1082_7_127j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨103533523,209715200,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1082_8_254j7 n1082_8_255j7
private theorem n1082_7_127j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨103533523,209715200,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1082_8_254j10 n1082_8_255j10
private theorem n1082_6_63j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨349413281,707788800,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1082_7_126j7 n1082_7_127j7
private theorem n1082_6_63j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨349413281,707788800,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1082_7_126j8 n1082_7_127j8
private theorem n1082_6_63j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨349413281,707788800,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1082_7_126j10 n1082_7_127j10
private theorem n1082_5_31j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨1617539,3276800,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1082_6_62j7 n1082_6_63j7
private theorem n1082_5_31j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨1617539,3276800,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1082_6_62j8 n1082_6_63j8
private theorem n1082_5_31j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨1617539,3276800,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1082_6_62j10 n1082_6_63j10
private theorem n1082_4_15j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨5458409,11059200,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1082_5_30j7 n1082_5_31j7
private theorem n1082_4_15j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨5458409,11059200,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1082_5_30j8 n1082_5_31j8
private theorem n1082_4_15j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨5458409,11059200,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1082_5_30j10 n1082_5_31j10
private theorem n1082_3_7j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨25263,51200,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1082_4_14j7 n1082_4_15j7
private theorem n1082_3_7j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨25263,51200,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1082_4_14j8 n1082_4_15j8
private theorem n1082_3_7j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨25263,51200,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1082_4_14j10 n1082_4_15j10
private theorem n1082_2_3j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨85211,172800,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1082_3_6j7 n1082_3_7j7
private theorem n1082_2_3j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨85211,172800,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1082_3_6j8 n1082_3_7j8
private theorem n1082_2_3j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨85211,172800,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1082_3_6j10 n1082_3_7j10
private theorem n1082_1_1j6 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨197,400,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1082_2_2j6 n1082_2_3j6
private theorem n1082_1_1j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨197,400,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1082_2_2j7 n1082_2_3j7
private theorem n1082_1_1j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨197,400,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1082_2_2j8 n1082_2_3j8
private theorem n1082_1_1j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨197,400,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1082_2_2j10 n1082_2_3j10
private theorem n1082_0_0j5 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1082_1_0j5 n1082_1_1j5
private theorem n1082_0_0j6 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1082_1_0j6 n1082_1_1j6
private theorem n1082_0_0j7 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1082_1_0j7 n1082_1_1j7
private theorem n1082_0_0j8 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1082_1_0j8 n1082_1_1j8
private theorem n1082_0_0j10 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1082_1_0j10 n1082_1_1j10
private theorem n1082_0_0j4 : SpanFeatureComponent (atomOwner ⟨1082,by decide⟩) 98 (⟨2653,5400,by decide,by decide⟩ : ℚ) (⟨1333,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion105.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1082_valid endpointValue1083_valid endpointPass1082_4
theorem atomReplay1082 : Numerics.SpanFeatureBounds (atomOwner ⟨1082,by decide⟩) (atomSpan ⟨1082,by decide⟩) (atomLeft ⟨1082,by decide⟩) (atomRight ⟨1082,by decide⟩) := by
  have hs : atomSpan ⟨1082,by decide⟩ = 98 := by decide +kernel
  have hl : atomLeft ⟨1082,by decide⟩ = (⟨2653,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1082,by decide⟩ = (⟨1333,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1082_0_0j0
  · exact n1082_0_0j1
  · exact n1082_0_0j2
  · exact n1082_0_0j3
  · exact n1082_0_0j4
  · exact n1082_0_0j5
  · exact n1082_0_0j6
  · exact n1082_0_0j7
  · exact n1082_0_0j8
  · exact n1082_0_0j9
  · exact n1082_0_0j10
private theorem n1083_0_0j0 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨99,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_0_0v (by simp) n1083_0_0t0
private theorem n1083_0_0j1 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨99,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_0_0v (by simp) n1083_0_0t1
private theorem n1083_0_0j2 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨99,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_0_0v (by simp) n1083_0_0t2
private theorem n1083_0_0j3 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨99,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_0_0v (by simp) n1083_0_0t3
private theorem n1083_0_0j9 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨99,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_0_0v (by simp) n1083_0_0t9
private theorem n1083_2_0j6 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨3163,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes98) n1083_2_0v (fun _ => activeSpan98) n1083_2_0t6
private theorem n1083_3_0j5 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨682867,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_3_0v (by simp) n1083_3_0t5
private theorem n1083_7_0j8 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨2795601727,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_7_0v (by simp) n1083_7_0t8
private theorem n1083_8_0j7 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨828311917,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_8_0v (by simp) n1083_8_0t7
private theorem n1083_8_0j10 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨828311917,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_8_0v (by simp) n1083_8_0t10
private theorem n1083_8_1j7 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨828311917,1677721600,by decide,by decide⟩ : ℚ) (⟨2795601727,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_8_1v (by simp) n1083_8_1t7
private theorem n1083_8_1j10 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨828311917,1677721600,by decide,by decide⟩ : ℚ) (⟨2795601727,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_8_1v (by simp) n1083_8_1t10
private theorem n1083_7_0j7 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨2795601727,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1083_8_0j7 n1083_8_1j7
private theorem n1083_7_0j10 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨2795601727,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1083_8_0j10 n1083_8_1j10
private theorem n1083_7_1j7 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨2795601727,5662310400,by decide,by decide⟩ : ℚ) (⟨12943053,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_7_1v (by simp) n1083_7_1t7
private theorem n1083_7_1j8 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨2795601727,5662310400,by decide,by decide⟩ : ℚ) (⟨12943053,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_7_1v (by simp) n1083_7_1t8
private theorem n1083_7_1j10 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨2795601727,5662310400,by decide,by decide⟩ : ℚ) (⟨12943053,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_7_1v (by simp) n1083_7_1t10
private theorem n1083_6_0j7 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨12943053,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1083_7_0j7 n1083_7_1j7
private theorem n1083_6_0j8 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨12943053,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1083_7_0j8 n1083_7_1j8
private theorem n1083_6_0j10 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨12943053,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1083_7_0j10 n1083_7_1j10
private theorem n1083_6_1j7 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨12943053,26214400,by decide,by decide⟩ : ℚ) (⟨43685839,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_6_1v (by simp) n1083_6_1t7
private theorem n1083_6_1j8 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨12943053,26214400,by decide,by decide⟩ : ℚ) (⟨43685839,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_6_1v (by simp) n1083_6_1t8
private theorem n1083_6_1j10 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨12943053,26214400,by decide,by decide⟩ : ℚ) (⟨43685839,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_6_1v (by simp) n1083_6_1t10
private theorem n1083_5_0j7 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨43685839,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1083_6_0j7 n1083_6_1j7
private theorem n1083_5_0j8 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨43685839,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1083_6_0j8 n1083_6_1j8
private theorem n1083_5_0j10 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨43685839,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1083_6_0j10 n1083_6_1j10
private theorem n1083_5_1j7 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨43685839,88473600,by decide,by decide⟩ : ℚ) (⟨202277,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_5_1v (by simp) n1083_5_1t7
private theorem n1083_5_1j8 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨43685839,88473600,by decide,by decide⟩ : ℚ) (⟨202277,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_5_1v (by simp) n1083_5_1t8
private theorem n1083_5_1j10 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨43685839,88473600,by decide,by decide⟩ : ℚ) (⟨202277,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_5_1v (by simp) n1083_5_1t10
private theorem n1083_4_0j7 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨202277,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1083_5_0j7 n1083_5_1j7
private theorem n1083_4_0j8 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨202277,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1083_5_0j8 n1083_5_1j8
private theorem n1083_4_0j10 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨202277,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1083_5_0j10 n1083_5_1j10
private theorem n1083_4_1j7 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨202277,409600,by decide,by decide⟩ : ℚ) (⟨682867,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_4_1v (by simp) n1083_4_1t7
private theorem n1083_4_1j8 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨202277,409600,by decide,by decide⟩ : ℚ) (⟨682867,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_4_1v (by simp) n1083_4_1t8
private theorem n1083_4_1j10 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨202277,409600,by decide,by decide⟩ : ℚ) (⟨682867,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_4_1v (by simp) n1083_4_1t10
private theorem n1083_3_0j7 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨682867,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1083_4_0j7 n1083_4_1j7
private theorem n1083_3_0j8 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨682867,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1083_4_0j8 n1083_4_1j8
private theorem n1083_3_0j10 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨682867,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1083_4_0j10 n1083_4_1j10
private theorem n1083_3_1j5 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨682867,1382400,by decide,by decide⟩ : ℚ) (⟨3163,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_3_1v (by simp) n1083_3_1t5
private theorem n1083_3_1j7 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨682867,1382400,by decide,by decide⟩ : ℚ) (⟨3163,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_3_1v (by simp) n1083_3_1t7
private theorem n1083_3_1j8 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨682867,1382400,by decide,by decide⟩ : ℚ) (⟨3163,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_3_1v (by simp) n1083_3_1t8
private theorem n1083_3_1j10 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨682867,1382400,by decide,by decide⟩ : ℚ) (⟨3163,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_3_1v (by simp) n1083_3_1t10
private theorem n1083_2_0j5 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨3163,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1083_3_0j5 n1083_3_1j5
private theorem n1083_2_0j7 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨3163,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1083_3_0j7 n1083_3_1j7
private theorem n1083_2_0j8 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨3163,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1083_3_0j8 n1083_3_1j8
private theorem n1083_2_0j10 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨3163,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1083_3_0j10 n1083_3_1j10
private theorem n1083_2_1j5 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨3163,6400,by decide,by decide⟩ : ℚ) (⟨2671,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_2_1v (by simp) n1083_2_1t5
private theorem n1083_2_1j6 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨3163,6400,by decide,by decide⟩ : ℚ) (⟨2671,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes98) n1083_2_1v (fun _ => activeSpan98) n1083_2_1t6
private theorem n1083_2_1j7 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨3163,6400,by decide,by decide⟩ : ℚ) (⟨2671,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_2_1v (by simp) n1083_2_1t7
private theorem n1083_2_1j8 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨3163,6400,by decide,by decide⟩ : ℚ) (⟨2671,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_2_1v (by simp) n1083_2_1t8
private theorem n1083_2_1j10 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨3163,6400,by decide,by decide⟩ : ℚ) (⟨2671,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_2_1v (by simp) n1083_2_1t10
private theorem n1083_1_0j5 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨2671,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1083_2_0j5 n1083_2_1j5
private theorem n1083_1_0j6 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨2671,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1083_2_0j6 n1083_2_1j6
private theorem n1083_1_0j7 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨2671,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1083_2_0j7 n1083_2_1j7
private theorem n1083_1_0j8 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨2671,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1083_2_0j8 n1083_2_1j8
private theorem n1083_1_0j10 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨2671,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1083_2_0j10 n1083_2_1j10
private theorem n1083_1_1j5 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨2671,5400,by decide,by decide⟩ : ℚ) (⟨99,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_1_1v (by simp) n1083_1_1t5
private theorem n1083_1_1j6 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨2671,5400,by decide,by decide⟩ : ℚ) (⟨99,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes98) n1083_1_1v (fun _ => activeSpan98) n1083_1_1t6
private theorem n1083_1_1j7 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨2671,5400,by decide,by decide⟩ : ℚ) (⟨99,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_1_1v (by simp) n1083_1_1t7
private theorem n1083_1_1j8 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨2671,5400,by decide,by decide⟩ : ℚ) (⟨99,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_1_1v (by simp) n1083_1_1t8
private theorem n1083_1_1j10 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨2671,5400,by decide,by decide⟩ : ℚ) (⟨99,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1083_1_1v (by simp) n1083_1_1t10
private theorem n1083_0_0j5 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨99,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1083_1_0j5 n1083_1_1j5
private theorem n1083_0_0j6 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨99,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1083_1_0j6 n1083_1_1j6
private theorem n1083_0_0j7 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨99,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1083_1_0j7 n1083_1_1j7
private theorem n1083_0_0j8 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨99,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1083_1_0j8 n1083_1_1j8
private theorem n1083_0_0j10 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨99,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1083_1_0j10 n1083_1_1j10
private theorem n1083_0_0j4 : SpanFeatureComponent (atomOwner ⟨1083,by decide⟩) 98 (⟨1333,2700,by decide,by decide⟩ : ℚ) (⟨99,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion105.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1083_valid endpointValue1084_valid endpointPass1083_4
theorem atomReplay1083 : Numerics.SpanFeatureBounds (atomOwner ⟨1083,by decide⟩) (atomSpan ⟨1083,by decide⟩) (atomLeft ⟨1083,by decide⟩) (atomRight ⟨1083,by decide⟩) := by
  have hs : atomSpan ⟨1083,by decide⟩ = 98 := by decide +kernel
  have hl : atomLeft ⟨1083,by decide⟩ = (⟨1333,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1083,by decide⟩ = (⟨99,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1083_0_0j0
  · exact n1083_0_0j1
  · exact n1083_0_0j2
  · exact n1083_0_0j3
  · exact n1083_0_0j4
  · exact n1083_0_0j5
  · exact n1083_0_0j6
  · exact n1083_0_0j7
  · exact n1083_0_0j8
  · exact n1083_0_0j9
  · exact n1083_0_0j10
private theorem n1084_0_0j0 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨99,200,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_0_0v (by simp) n1084_0_0t0
private theorem n1084_0_0j1 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨99,200,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_0_0v (by simp) n1084_0_0t1
private theorem n1084_0_0j2 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨99,200,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_0_0v (by simp) n1084_0_0t2
private theorem n1084_0_0j3 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨99,200,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_0_0v (by simp) n1084_0_0t3
private theorem n1084_0_0j5 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨99,200,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_0_0v (by simp) n1084_0_0t5
private theorem n1084_0_0j9 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨99,200,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_0_0v (by simp) n1084_0_0t9
private theorem n1084_1_0j6 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨99,200,by decide,by decide⟩ : ℚ) (⟨107,216,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes99) n1084_1_0v (fun _ => activeSpan99) n1084_1_0t6
private theorem n1084_1_0j7 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨99,200,by decide,by decide⟩ : ℚ) (⟨107,216,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_1_0v (by simp) n1084_1_0t7
private theorem n1084_1_0j8 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨99,200,by decide,by decide⟩ : ℚ) (⟨107,216,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_1_0v (by simp) n1084_1_0t8
private theorem n1084_1_0j10 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨99,200,by decide,by decide⟩ : ℚ) (⟨107,216,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_1_0v (by simp) n1084_1_0t10
private theorem n1084_2_2j6 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨107,216,by decide,by decide⟩ : ℚ) (⟨3173,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes99) n1084_2_2v (fun _ => activeSpan99) n1084_2_2t6
private theorem n1084_2_2j7 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨107,216,by decide,by decide⟩ : ℚ) (⟨3173,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_2_2v (by simp) n1084_2_2t7
private theorem n1084_2_2j8 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨107,216,by decide,by decide⟩ : ℚ) (⟨3173,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_2_2v (by simp) n1084_2_2t8
private theorem n1084_2_2j10 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨107,216,by decide,by decide⟩ : ℚ) (⟨3173,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_2_2v (by simp) n1084_2_2t10
private theorem n1084_2_3j6 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨3173,6400,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes99) n1084_2_3v (fun _ => activeSpan99) n1084_2_3t6
private theorem n1084_3_6j7 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨3173,6400,by decide,by decide⟩ : ℚ) (⟨685709,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_3_6v (by simp) n1084_3_6t7
private theorem n1084_3_6j8 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨3173,6400,by decide,by decide⟩ : ℚ) (⟨685709,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_3_6v (by simp) n1084_3_6t8
private theorem n1084_3_6j10 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨3173,6400,by decide,by decide⟩ : ℚ) (⟨685709,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_3_6v (by simp) n1084_3_6t10
private theorem n1084_4_14j7 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨685709,1382400,by decide,by decide⟩ : ℚ) (⟨203227,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_4_14v (by simp) n1084_4_14t7
private theorem n1084_4_14j8 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨685709,1382400,by decide,by decide⟩ : ℚ) (⟨203227,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_4_14v (by simp) n1084_4_14t8
private theorem n1084_4_14j10 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨685709,1382400,by decide,by decide⟩ : ℚ) (⟨203227,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_4_14v (by simp) n1084_4_14t10
private theorem n1084_5_30j7 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨203227,409600,by decide,by decide⟩ : ℚ) (⟨1756121,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_5_30v (by simp) n1084_5_30t7
private theorem n1084_5_30j8 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨203227,409600,by decide,by decide⟩ : ℚ) (⟨1756121,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_5_30v (by simp) n1084_5_30t8
private theorem n1084_5_30j10 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨203227,409600,by decide,by decide⟩ : ℚ) (⟨1756121,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_5_30v (by simp) n1084_5_30t10
private theorem n1084_6_62j7 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨1756121,3538944,by decide,by decide⟩ : ℚ) (⟨13009203,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_6_62v (by simp) n1084_6_62t7
private theorem n1084_6_62j8 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨1756121,3538944,by decide,by decide⟩ : ℚ) (⟨13009203,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_6_62v (by simp) n1084_6_62t8
private theorem n1084_6_62j10 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨1756121,3538944,by decide,by decide⟩ : ℚ) (⟨13009203,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_6_62v (by simp) n1084_6_62t10
private theorem n1084_7_126j7 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨13009203,26214400,by decide,by decide⟩ : ℚ) (⟨2810085569,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_7_126v (by simp) n1084_7_126t7
private theorem n1084_7_126j8 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨13009203,26214400,by decide,by decide⟩ : ℚ) (⟨2810085569,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_7_126v (by simp) n1084_7_126t8
private theorem n1084_7_126j10 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨13009203,26214400,by decide,by decide⟩ : ℚ) (⟨2810085569,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_7_126v (by simp) n1084_7_126t10
private theorem n1084_7_127j8 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨2810085569,5662310400,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_7_127v (by simp) n1084_7_127t8
private theorem n1084_8_254j7 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨2810085569,5662310400,by decide,by decide⟩ : ℚ) (⟨832632467,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_8_254v (by simp) n1084_8_254t7
private theorem n1084_8_254j10 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨2810085569,5662310400,by decide,by decide⟩ : ℚ) (⟨832632467,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_8_254v (by simp) n1084_8_254t10
private theorem n1084_8_255j7 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨832632467,1677721600,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_8_255v (by simp) n1084_8_255t7
private theorem n1084_8_255j10 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨832632467,1677721600,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1084_8_255v (by simp) n1084_8_255t10
private theorem n1084_7_127j7 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨2810085569,5662310400,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1084_8_254j7 n1084_8_255j7
private theorem n1084_7_127j10 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨2810085569,5662310400,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1084_8_254j10 n1084_8_255j10
private theorem n1084_6_63j7 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨13009203,26214400,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1084_7_126j7 n1084_7_127j7
private theorem n1084_6_63j8 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨13009203,26214400,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1084_7_126j8 n1084_7_127j8
private theorem n1084_6_63j10 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨13009203,26214400,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1084_7_126j10 n1084_7_127j10
private theorem n1084_5_31j7 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨1756121,3538944,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1084_6_62j7 n1084_6_63j7
private theorem n1084_5_31j8 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨1756121,3538944,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1084_6_62j8 n1084_6_63j8
private theorem n1084_5_31j10 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨1756121,3538944,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1084_6_62j10 n1084_6_63j10
private theorem n1084_4_15j7 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨203227,409600,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1084_5_30j7 n1084_5_31j7
private theorem n1084_4_15j8 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨203227,409600,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1084_5_30j8 n1084_5_31j8
private theorem n1084_4_15j10 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨203227,409600,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1084_5_30j10 n1084_5_31j10
private theorem n1084_3_7j7 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨685709,1382400,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1084_4_14j7 n1084_4_15j7
private theorem n1084_3_7j8 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨685709,1382400,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1084_4_14j8 n1084_4_15j8
private theorem n1084_3_7j10 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨685709,1382400,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1084_4_14j10 n1084_4_15j10
private theorem n1084_2_3j7 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨3173,6400,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1084_3_6j7 n1084_3_7j7
private theorem n1084_2_3j8 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨3173,6400,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1084_3_6j8 n1084_3_7j8
private theorem n1084_2_3j10 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨3173,6400,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1084_3_6j10 n1084_3_7j10
private theorem n1084_1_1j6 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨107,216,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1084_2_2j6 n1084_2_3j6
private theorem n1084_1_1j7 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨107,216,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1084_2_2j7 n1084_2_3j7
private theorem n1084_1_1j8 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨107,216,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1084_2_2j8 n1084_2_3j8
private theorem n1084_1_1j10 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨107,216,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1084_2_2j10 n1084_2_3j10
private theorem n1084_0_0j6 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨99,200,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1084_1_0j6 n1084_1_1j6
private theorem n1084_0_0j7 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨99,200,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1084_1_0j7 n1084_1_1j7
private theorem n1084_0_0j8 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨99,200,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1084_1_0j8 n1084_1_1j8
private theorem n1084_0_0j10 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨99,200,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1084_1_0j10 n1084_1_1j10
private theorem n1084_0_0j4 : SpanFeatureComponent (atomOwner ⟨1084,by decide⟩) 99 (⟨99,200,by decide,by decide⟩ : ℚ) (⟨67,135,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion106.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1084_valid endpointValue1085_valid endpointPass1084_4
theorem atomReplay1084 : Numerics.SpanFeatureBounds (atomOwner ⟨1084,by decide⟩) (atomSpan ⟨1084,by decide⟩) (atomLeft ⟨1084,by decide⟩) (atomRight ⟨1084,by decide⟩) := by
  have hs : atomSpan ⟨1084,by decide⟩ = 99 := by decide +kernel
  have hl : atomLeft ⟨1084,by decide⟩ = (⟨99,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1084,by decide⟩ = (⟨67,135,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1084_0_0j0
  · exact n1084_0_0j1
  · exact n1084_0_0j2
  · exact n1084_0_0j3
  · exact n1084_0_0j4
  · exact n1084_0_0j5
  · exact n1084_0_0j6
  · exact n1084_0_0j7
  · exact n1084_0_0j8
  · exact n1084_0_0j9
  · exact n1084_0_0j10
private theorem n1085_0_0j0 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_0_0v (by simp) n1085_0_0t0
private theorem n1085_0_0j1 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_0_0v (by simp) n1085_0_0t1
private theorem n1085_0_0j2 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_0_0v (by simp) n1085_0_0t2
private theorem n1085_0_0j3 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_0_0v (by simp) n1085_0_0t3
private theorem n1085_0_0j9 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_0_0v (by simp) n1085_0_0t9
private theorem n1085_3_0j6 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨85861,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes99) n1085_3_0v (fun _ => activeSpan99) n1085_3_0t6
private theorem n1085_4_0j5 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨1017,2048,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_4_0v (by simp) n1085_4_0t5
private theorem n1085_8_0j8 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨4163381,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_8_0v (by simp) n1085_8_0t8
private theorem n1085_9_0j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨22481863039,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_9_0v (by simp) n1085_9_0t7
private theorem n1085_9_0j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨22481863039,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_9_0v (by simp) n1085_9_0t10
private theorem n1085_9_1j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨22481863039,45298483200,by decide,by decide⟩ : ℚ) (⟨4163381,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_9_1v (by simp) n1085_9_1t7
private theorem n1085_9_1j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨22481863039,45298483200,by decide,by decide⟩ : ℚ) (⟨4163381,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_9_1v (by simp) n1085_9_1t10
private theorem n1085_8_0j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨4163381,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1085_9_0j7 n1085_9_1j7
private theorem n1085_8_0j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨4163381,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1085_9_0j10 n1085_9_1j10
private theorem n1085_8_1j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨4163381,8388608,by decide,by decide⟩ : ℚ) (⟨351297631,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_8_1v (by simp) n1085_8_1t7
private theorem n1085_8_1j8 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨4163381,8388608,by decide,by decide⟩ : ℚ) (⟨351297631,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_8_1v (by simp) n1085_8_1t8
private theorem n1085_8_1j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨4163381,8388608,by decide,by decide⟩ : ℚ) (⟨351297631,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_8_1v (by simp) n1085_8_1t10
private theorem n1085_7_0j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨351297631,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1085_8_0j7 n1085_8_1j7
private theorem n1085_7_0j8 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨351297631,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1085_8_0j8 n1085_8_1j8
private theorem n1085_7_0j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨351297631,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1085_8_0j10 n1085_8_1j10
private theorem n1085_7_1j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨351297631,707788800,by decide,by decide⟩ : ℚ) (⟨1626493,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_7_1v (by simp) n1085_7_1t7
private theorem n1085_7_1j8 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨351297631,707788800,by decide,by decide⟩ : ℚ) (⟨1626493,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_7_1v (by simp) n1085_7_1t8
private theorem n1085_7_1j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨351297631,707788800,by decide,by decide⟩ : ℚ) (⟨1626493,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_7_1v (by simp) n1085_7_1t10
private theorem n1085_6_0j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨1626493,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1085_7_0j7 n1085_7_1j7
private theorem n1085_6_0j8 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨1626493,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1085_7_0j8 n1085_7_1j8
private theorem n1085_6_0j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨1626493,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1085_7_0j10 n1085_7_1j10
private theorem n1085_6_1j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨1626493,3276800,by decide,by decide⟩ : ℚ) (⟨5490199,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_6_1v (by simp) n1085_6_1t7
private theorem n1085_6_1j8 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨1626493,3276800,by decide,by decide⟩ : ℚ) (⟨5490199,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_6_1v (by simp) n1085_6_1t8
private theorem n1085_6_1j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨1626493,3276800,by decide,by decide⟩ : ℚ) (⟨5490199,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_6_1v (by simp) n1085_6_1t10
private theorem n1085_5_0j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨5490199,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1085_6_0j7 n1085_6_1j7
private theorem n1085_5_0j8 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨5490199,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1085_6_0j8 n1085_6_1j8
private theorem n1085_5_0j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨5490199,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1085_6_0j10 n1085_6_1j10
private theorem n1085_5_1j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨5490199,11059200,by decide,by decide⟩ : ℚ) (⟨1017,2048,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_5_1v (by simp) n1085_5_1t7
private theorem n1085_5_1j8 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨5490199,11059200,by decide,by decide⟩ : ℚ) (⟨1017,2048,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_5_1v (by simp) n1085_5_1t8
private theorem n1085_5_1j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨5490199,11059200,by decide,by decide⟩ : ℚ) (⟨1017,2048,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_5_1v (by simp) n1085_5_1t10
private theorem n1085_4_0j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨1017,2048,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1085_5_0j7 n1085_5_1j7
private theorem n1085_4_0j8 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨1017,2048,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1085_5_0j8 n1085_5_1j8
private theorem n1085_4_0j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨1017,2048,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1085_5_0j10 n1085_5_1j10
private theorem n1085_4_1j5 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨1017,2048,by decide,by decide⟩ : ℚ) (⟨85861,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_4_1v (by simp) n1085_4_1t5
private theorem n1085_4_1j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨1017,2048,by decide,by decide⟩ : ℚ) (⟨85861,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_4_1v (by simp) n1085_4_1t7
private theorem n1085_4_1j8 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨1017,2048,by decide,by decide⟩ : ℚ) (⟨85861,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_4_1v (by simp) n1085_4_1t8
private theorem n1085_4_1j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨1017,2048,by decide,by decide⟩ : ℚ) (⟨85861,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_4_1v (by simp) n1085_4_1t10
private theorem n1085_3_0j5 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨85861,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1085_4_0j5 n1085_4_1j5
private theorem n1085_3_0j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨85861,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1085_4_0j7 n1085_4_1j7
private theorem n1085_3_0j8 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨85861,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1085_4_0j8 n1085_4_1j8
private theorem n1085_3_0j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨85861,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1085_4_0j10 n1085_4_1j10
private theorem n1085_3_1j5 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨85861,172800,by decide,by decide⟩ : ℚ) (⟨199,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_3_1v (by simp) n1085_3_1t5
private theorem n1085_3_1j6 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨85861,172800,by decide,by decide⟩ : ℚ) (⟨199,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes99) n1085_3_1v (fun _ => activeSpan99) n1085_3_1t6
private theorem n1085_3_1j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨85861,172800,by decide,by decide⟩ : ℚ) (⟨199,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_3_1v (by simp) n1085_3_1t7
private theorem n1085_3_1j8 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨85861,172800,by decide,by decide⟩ : ℚ) (⟨199,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_3_1v (by simp) n1085_3_1t8
private theorem n1085_3_1j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨85861,172800,by decide,by decide⟩ : ℚ) (⟨199,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_3_1v (by simp) n1085_3_1t10
private theorem n1085_2_0j5 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨199,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1085_3_0j5 n1085_3_1j5
private theorem n1085_2_0j6 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨199,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1085_3_0j6 n1085_3_1j6
private theorem n1085_2_0j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨199,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1085_3_0j7 n1085_3_1j7
private theorem n1085_2_0j8 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨199,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1085_3_0j8 n1085_3_1j8
private theorem n1085_2_0j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨199,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1085_3_0j10 n1085_3_1j10
private theorem n1085_2_1j5 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨199,400,by decide,by decide⟩ : ℚ) (⟨2693,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_2_1v (by simp) n1085_2_1t5
private theorem n1085_2_1j6 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨199,400,by decide,by decide⟩ : ℚ) (⟨2693,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes99) n1085_2_1v (fun _ => activeSpan99) n1085_2_1t6
private theorem n1085_2_1j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨199,400,by decide,by decide⟩ : ℚ) (⟨2693,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_2_1v (by simp) n1085_2_1t7
private theorem n1085_2_1j8 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨199,400,by decide,by decide⟩ : ℚ) (⟨2693,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_2_1v (by simp) n1085_2_1t8
private theorem n1085_2_1j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨199,400,by decide,by decide⟩ : ℚ) (⟨2693,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_2_1v (by simp) n1085_2_1t10
private theorem n1085_1_0j5 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨2693,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1085_2_0j5 n1085_2_1j5
private theorem n1085_1_0j6 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨2693,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1085_2_0j6 n1085_2_1j6
private theorem n1085_1_0j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨2693,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1085_2_0j7 n1085_2_1j7
private theorem n1085_1_0j8 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨2693,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1085_2_0j8 n1085_2_1j8
private theorem n1085_1_0j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨2693,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1085_2_0j10 n1085_2_1j10
private theorem n1085_1_1j5 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨2693,5400,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_1_1v (by simp) n1085_1_1t5
private theorem n1085_2_2j6 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨2693,5400,by decide,by decide⟩ : ℚ) (⟨1349,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes99) n1085_2_2v (fun _ => activeSpan99) n1085_2_2t6
private theorem n1085_2_2j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨2693,5400,by decide,by decide⟩ : ℚ) (⟨1349,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_2_2v (by simp) n1085_2_2t7
private theorem n1085_2_2j8 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨2693,5400,by decide,by decide⟩ : ℚ) (⟨1349,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_2_2v (by simp) n1085_2_2t8
private theorem n1085_2_2j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨2693,5400,by decide,by decide⟩ : ℚ) (⟨1349,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_2_2v (by simp) n1085_2_2t10
private theorem n1085_2_3j6 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨1349,2700,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes99) n1085_2_3v (fun _ => activeSpan99) n1085_2_3t6
private theorem n1085_2_3j8 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨1349,2700,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_2_3v (by simp) n1085_2_3t8
private theorem n1085_3_6j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨1349,2700,by decide,by decide⟩ : ℚ) (⟨86383,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_3_6v (by simp) n1085_3_6t7
private theorem n1085_3_6j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨1349,2700,by decide,by decide⟩ : ℚ) (⟨86383,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_3_6v (by simp) n1085_3_6t10
private theorem n1085_4_14j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨86383,172800,by decide,by decide⟩ : ℚ) (⟨138233,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_4_14v (by simp) n1085_4_14t7
private theorem n1085_4_14j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨86383,172800,by decide,by decide⟩ : ℚ) (⟨138233,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_4_14v (by simp) n1085_4_14t10
private theorem n1085_4_15j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨138233,276480,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_4_15v (by simp) n1085_4_15t7
private theorem n1085_5_30j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨138233,276480,by decide,by decide⟩ : ℚ) (⟨5529529,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_5_30v (by simp) n1085_5_30t10
private theorem n1085_6_62j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨5529529,11059200,by decide,by decide⟩ : ℚ) (⟨44236657,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_6_62v (by simp) n1085_6_62t10
private theorem n1085_7_126j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨44236657,88473600,by decide,by decide⟩ : ℚ) (⟨353894113,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_7_126v (by simp) n1085_7_126t10
private theorem n1085_7_127j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨353894113,707788800,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1085_7_127v (by simp) n1085_7_127t10
private theorem n1085_6_63j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨44236657,88473600,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1085_7_126j10 n1085_7_127j10
private theorem n1085_5_31j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨5529529,11059200,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1085_6_62j10 n1085_6_63j10
private theorem n1085_4_15j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨138233,276480,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1085_5_30j10 n1085_5_31j10
private theorem n1085_3_7j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨86383,172800,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1085_4_14j7 n1085_4_15j7
private theorem n1085_3_7j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨86383,172800,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1085_4_14j10 n1085_4_15j10
private theorem n1085_2_3j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨1349,2700,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1085_3_6j7 n1085_3_7j7
private theorem n1085_2_3j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨1349,2700,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1085_3_6j10 n1085_3_7j10
private theorem n1085_1_1j6 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨2693,5400,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1085_2_2j6 n1085_2_3j6
private theorem n1085_1_1j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨2693,5400,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1085_2_2j7 n1085_2_3j7
private theorem n1085_1_1j8 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨2693,5400,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1085_2_2j8 n1085_2_3j8
private theorem n1085_1_1j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨2693,5400,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1085_2_2j10 n1085_2_3j10
private theorem n1085_0_0j5 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1085_1_0j5 n1085_1_1j5
private theorem n1085_0_0j6 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1085_1_0j6 n1085_1_1j6
private theorem n1085_0_0j7 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1085_1_0j7 n1085_1_1j7
private theorem n1085_0_0j8 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1085_1_0j8 n1085_1_1j8
private theorem n1085_0_0j10 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1085_1_0j10 n1085_1_1j10
private theorem n1085_0_0j4 : SpanFeatureComponent (atomOwner ⟨1085,by decide⟩) 99 (⟨67,135,by decide,by decide⟩ : ℚ) (⟨1,2,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion106.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1085_valid endpointValue1086_valid endpointPass1085_4
theorem atomReplay1085 : Numerics.SpanFeatureBounds (atomOwner ⟨1085,by decide⟩) (atomSpan ⟨1085,by decide⟩) (atomLeft ⟨1085,by decide⟩) (atomRight ⟨1085,by decide⟩) := by
  have hs : atomSpan ⟨1085,by decide⟩ = 99 := by decide +kernel
  have hl : atomLeft ⟨1085,by decide⟩ = (⟨67,135,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1085,by decide⟩ = (⟨1,2,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1085_0_0j0
  · exact n1085_0_0j1
  · exact n1085_0_0j2
  · exact n1085_0_0j3
  · exact n1085_0_0j4
  · exact n1085_0_0j5
  · exact n1085_0_0j6
  · exact n1085_0_0j7
  · exact n1085_0_0j8
  · exact n1085_0_0j9
  · exact n1085_0_0j10
private theorem n1086_0_0j0 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1,2,by decide,by decide⟩ : ℚ) (⟨68,135,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_0_0v (by simp) n1086_0_0t0
private theorem n1086_0_0j1 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1,2,by decide,by decide⟩ : ℚ) (⟨68,135,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_0_0v (by simp) n1086_0_0t1
private theorem n1086_0_0j2 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1,2,by decide,by decide⟩ : ℚ) (⟨68,135,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_0_0v (by simp) n1086_0_0t2
private theorem n1086_0_0j3 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1,2,by decide,by decide⟩ : ℚ) (⟨68,135,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_0_0v (by simp) n1086_0_0t3
private theorem n1086_0_0j6 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1,2,by decide,by decide⟩ : ℚ) (⟨68,135,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes100) n1086_0_0v (fun _ => activeSpan100) n1086_0_0t6
private theorem n1086_0_0j7 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1,2,by decide,by decide⟩ : ℚ) (⟨68,135,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_0_0v (by simp) n1086_0_0t7
private theorem n1086_0_0j8 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1,2,by decide,by decide⟩ : ℚ) (⟨68,135,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_0_0v (by simp) n1086_0_0t8
private theorem n1086_0_0j9 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1,2,by decide,by decide⟩ : ℚ) (⟨68,135,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_0_0v (by simp) n1086_0_0t9
private theorem n1086_2_0j5 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1,2,by decide,by decide⟩ : ℚ) (⟨1351,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_2_0v (by simp) n1086_2_0t5
private theorem n1086_7_0j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1,2,by decide,by decide⟩ : ℚ) (⟨353894687,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_7_0v (by simp) n1086_7_0t10
private theorem n1086_7_1j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨353894687,707788800,by decide,by decide⟩ : ℚ) (⟨44236943,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_7_1v (by simp) n1086_7_1t10
private theorem n1086_6_0j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1,2,by decide,by decide⟩ : ℚ) (⟨44236943,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1086_7_0j10 n1086_7_1j10
private theorem n1086_6_1j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨44236943,88473600,by decide,by decide⟩ : ℚ) (⟨5529671,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_6_1v (by simp) n1086_6_1t10
private theorem n1086_5_0j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1,2,by decide,by decide⟩ : ℚ) (⟨5529671,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1086_6_0j10 n1086_6_1j10
private theorem n1086_5_1j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨5529671,11059200,by decide,by decide⟩ : ℚ) (⟨138247,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_5_1v (by simp) n1086_5_1t10
private theorem n1086_4_0j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1,2,by decide,by decide⟩ : ℚ) (⟨138247,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1086_5_0j10 n1086_5_1j10
private theorem n1086_4_1j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨138247,276480,by decide,by decide⟩ : ℚ) (⟨86417,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_4_1v (by simp) n1086_4_1t10
private theorem n1086_3_0j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1,2,by decide,by decide⟩ : ℚ) (⟨86417,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1086_4_0j10 n1086_4_1j10
private theorem n1086_3_1j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨86417,172800,by decide,by decide⟩ : ℚ) (⟨1351,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_3_1v (by simp) n1086_3_1t10
private theorem n1086_2_0j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1,2,by decide,by decide⟩ : ℚ) (⟨1351,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1086_3_0j10 n1086_3_1j10
private theorem n1086_2_1j5 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1351,2700,by decide,by decide⟩ : ℚ) (⟨2707,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_2_1v (by simp) n1086_2_1t5
private theorem n1086_2_1j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1351,2700,by decide,by decide⟩ : ℚ) (⟨2707,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_2_1v (by simp) n1086_2_1t10
private theorem n1086_1_0j5 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1,2,by decide,by decide⟩ : ℚ) (⟨2707,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1086_2_0j5 n1086_2_1j5
private theorem n1086_1_0j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1,2,by decide,by decide⟩ : ℚ) (⟨2707,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1086_2_0j10 n1086_2_1j10
private theorem n1086_1_1j5 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨2707,5400,by decide,by decide⟩ : ℚ) (⟨68,135,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_1_1v (by simp) n1086_1_1t5
private theorem n1086_2_2j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨2707,5400,by decide,by decide⟩ : ℚ) (⟨201,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_2_2v (by simp) n1086_2_2t10
private theorem n1086_3_6j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨201,400,by decide,by decide⟩ : ℚ) (⟨86939,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_3_6v (by simp) n1086_3_6t10
private theorem n1086_4_14j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨86939,172800,by decide,by decide⟩ : ℚ) (⟨1031,2048,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_4_14v (by simp) n1086_4_14t10
private theorem n1086_5_30j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1031,2048,by decide,by decide⟩ : ℚ) (⟨5569001,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_5_30v (by simp) n1086_5_30t10
private theorem n1086_6_62j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨5569001,11059200,by decide,by decide⟩ : ℚ) (⟨1650307,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_6_62v (by simp) n1086_6_62t10
private theorem n1086_7_126j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1650307,3276800,by decide,by decide⟩ : ℚ) (⟨356491169,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_7_126v (by simp) n1086_7_126t10
private theorem n1086_8_254j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨356491169,707788800,by decide,by decide⟩ : ℚ) (⟨4225227,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_8_254v (by simp) n1086_8_254t10
private theorem n1086_9_510j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨4225227,8388608,by decide,by decide⟩ : ℚ) (⟨22816620161,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_9_510v (by simp) n1086_9_510t10
private theorem n1086_9_511j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨22816620161,45298483200,by decide,by decide⟩ : ℚ) (⟨68,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1086_9_511v (by simp) n1086_9_511t10
private theorem n1086_8_255j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨4225227,8388608,by decide,by decide⟩ : ℚ) (⟨68,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1086_9_510j10 n1086_9_511j10
private theorem n1086_7_127j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨356491169,707788800,by decide,by decide⟩ : ℚ) (⟨68,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1086_8_254j10 n1086_8_255j10
private theorem n1086_6_63j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1650307,3276800,by decide,by decide⟩ : ℚ) (⟨68,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1086_7_126j10 n1086_7_127j10
private theorem n1086_5_31j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨5569001,11059200,by decide,by decide⟩ : ℚ) (⟨68,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1086_6_62j10 n1086_6_63j10
private theorem n1086_4_15j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1031,2048,by decide,by decide⟩ : ℚ) (⟨68,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1086_5_30j10 n1086_5_31j10
private theorem n1086_3_7j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨86939,172800,by decide,by decide⟩ : ℚ) (⟨68,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1086_4_14j10 n1086_4_15j10
private theorem n1086_2_3j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨201,400,by decide,by decide⟩ : ℚ) (⟨68,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1086_3_6j10 n1086_3_7j10
private theorem n1086_1_1j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨2707,5400,by decide,by decide⟩ : ℚ) (⟨68,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1086_2_2j10 n1086_2_3j10
private theorem n1086_0_0j5 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1,2,by decide,by decide⟩ : ℚ) (⟨68,135,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1086_1_0j5 n1086_1_1j5
private theorem n1086_0_0j10 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1,2,by decide,by decide⟩ : ℚ) (⟨68,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1086_1_0j10 n1086_1_1j10
private theorem n1086_0_0j4 : SpanFeatureComponent (atomOwner ⟨1086,by decide⟩) 100 (⟨1,2,by decide,by decide⟩ : ℚ) (⟨68,135,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion107.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1086_valid endpointValue1087_valid endpointPass1086_4
theorem atomReplay1086 : Numerics.SpanFeatureBounds (atomOwner ⟨1086,by decide⟩) (atomSpan ⟨1086,by decide⟩) (atomLeft ⟨1086,by decide⟩) (atomRight ⟨1086,by decide⟩) := by
  have hs : atomSpan ⟨1086,by decide⟩ = 100 := by decide +kernel
  have hl : atomLeft ⟨1086,by decide⟩ = (⟨1,2,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1086,by decide⟩ = (⟨68,135,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1086_0_0j0
  · exact n1086_0_0j1
  · exact n1086_0_0j2
  · exact n1086_0_0j3
  · exact n1086_0_0j4
  · exact n1086_0_0j5
  · exact n1086_0_0j6
  · exact n1086_0_0j7
  · exact n1086_0_0j8
  · exact n1086_0_0j9
  · exact n1086_0_0j10
private theorem n1087_0_0j0 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨68,135,by decide,by decide⟩ : ℚ) (⟨101,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1087_0_0v (by simp) n1087_0_0t0
private theorem n1087_0_0j1 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨68,135,by decide,by decide⟩ : ℚ) (⟨101,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1087_0_0v (by simp) n1087_0_0t1
private theorem n1087_0_0j2 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨68,135,by decide,by decide⟩ : ℚ) (⟨101,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1087_0_0v (by simp) n1087_0_0t2
private theorem n1087_0_0j3 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨68,135,by decide,by decide⟩ : ℚ) (⟨101,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1087_0_0v (by simp) n1087_0_0t3
private theorem n1087_0_0j6 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨68,135,by decide,by decide⟩ : ℚ) (⟨101,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes100) n1087_0_0v (fun _ => activeSpan100) n1087_0_0t6
private theorem n1087_0_0j7 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨68,135,by decide,by decide⟩ : ℚ) (⟨101,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1087_0_0v (by simp) n1087_0_0t7
private theorem n1087_0_0j8 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨68,135,by decide,by decide⟩ : ℚ) (⟨101,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1087_0_0v (by simp) n1087_0_0t8
private theorem n1087_0_0j9 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨68,135,by decide,by decide⟩ : ℚ) (⟨101,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1087_0_0v (by simp) n1087_0_0t9
private theorem n1087_1_0j5 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨68,135,by decide,by decide⟩ : ℚ) (⟨109,216,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1087_1_0v (by simp) n1087_1_0t5
private theorem n1087_8_0j10 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨68,135,by decide,by decide⟩ : ℚ) (⟨845089133,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1087_8_0v (by simp) n1087_8_0t10
private theorem n1087_8_1j10 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨845089133,1677721600,by decide,by decide⟩ : ℚ) (⟨2852224831,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1087_8_1v (by simp) n1087_8_1t10
private theorem n1087_7_0j10 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨68,135,by decide,by decide⟩ : ℚ) (⟨2852224831,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1087_8_0j10 n1087_8_1j10
private theorem n1087_7_1j10 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨2852224831,5662310400,by decide,by decide⟩ : ℚ) (⟨13205197,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1087_7_1v (by simp) n1087_7_1t10
private theorem n1087_6_0j10 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨68,135,by decide,by decide⟩ : ℚ) (⟨13205197,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1087_7_0j10 n1087_7_1j10
private theorem n1087_6_1j10 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨13205197,26214400,by decide,by decide⟩ : ℚ) (⟨1782823,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1087_6_1v (by simp) n1087_6_1t10
private theorem n1087_5_0j10 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨68,135,by decide,by decide⟩ : ℚ) (⟨1782823,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1087_6_0j10 n1087_6_1j10
private theorem n1087_5_1j10 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨1782823,3538944,by decide,by decide⟩ : ℚ) (⟨206373,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1087_5_1v (by simp) n1087_5_1t10
private theorem n1087_4_0j10 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨68,135,by decide,by decide⟩ : ℚ) (⟨206373,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1087_5_0j10 n1087_5_1j10
private theorem n1087_4_1j10 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨206373,409600,by decide,by decide⟩ : ℚ) (⟨696691,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1087_4_1v (by simp) n1087_4_1t10
private theorem n1087_3_0j10 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨68,135,by decide,by decide⟩ : ℚ) (⟨696691,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1087_4_0j10 n1087_4_1j10
private theorem n1087_3_1j10 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨696691,1382400,by decide,by decide⟩ : ℚ) (⟨3227,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1087_3_1v (by simp) n1087_3_1t10
private theorem n1087_2_0j10 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨68,135,by decide,by decide⟩ : ℚ) (⟨3227,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1087_3_0j10 n1087_3_1j10
private theorem n1087_2_1j10 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨3227,6400,by decide,by decide⟩ : ℚ) (⟨109,216,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1087_2_1v (by simp) n1087_2_1t10
private theorem n1087_1_0j10 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨68,135,by decide,by decide⟩ : ℚ) (⟨109,216,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1087_2_0j10 n1087_2_1j10
private theorem n1087_1_1j5 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨109,216,by decide,by decide⟩ : ℚ) (⟨101,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1087_1_1v (by simp) n1087_1_1t5
private theorem n1087_1_1j10 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨109,216,by decide,by decide⟩ : ℚ) (⟨101,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1087_1_1v (by simp) n1087_1_1t10
private theorem n1087_0_0j5 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨68,135,by decide,by decide⟩ : ℚ) (⟨101,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1087_1_0j5 n1087_1_1j5
private theorem n1087_0_0j10 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨68,135,by decide,by decide⟩ : ℚ) (⟨101,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1087_1_0j10 n1087_1_1j10
private theorem n1087_0_0j4 : SpanFeatureComponent (atomOwner ⟨1087,by decide⟩) 100 (⟨68,135,by decide,by decide⟩ : ℚ) (⟨101,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion107.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1087_valid endpointValue1088_valid endpointPass1087_4
theorem atomReplay1087 : Numerics.SpanFeatureBounds (atomOwner ⟨1087,by decide⟩) (atomSpan ⟨1087,by decide⟩) (atomLeft ⟨1087,by decide⟩) (atomRight ⟨1087,by decide⟩) := by
  have hs : atomSpan ⟨1087,by decide⟩ = 100 := by decide +kernel
  have hl : atomLeft ⟨1087,by decide⟩ = (⟨68,135,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1087,by decide⟩ = (⟨101,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1087_0_0j0
  · exact n1087_0_0j1
  · exact n1087_0_0j2
  · exact n1087_0_0j3
  · exact n1087_0_0j4
  · exact n1087_0_0j5
  · exact n1087_0_0j6
  · exact n1087_0_0j7
  · exact n1087_0_0j8
  · exact n1087_0_0j9
  · exact n1087_0_0j10

theorem replayPart33 : CoversIndices AtomReplayed 1056 1088 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1056 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1056
  · intro h
    exact atomReplay1057
  · intro h
    exact atomReplay1058
  · intro h
    exact atomReplay1059
  · intro h
    exact atomReplay1060
  · intro h
    exact atomReplay1061
  · intro h
    exact atomReplay1062
  · intro h
    exact atomReplay1063
  · intro h
    exact atomReplay1064
  · intro h
    exact atomReplay1065
  · intro h
    exact atomReplay1066
  · intro h
    exact atomReplay1067
  · intro h
    exact atomReplay1068
  · intro h
    exact atomReplay1069
  · intro h
    exact atomReplay1070
  · intro h
    exact atomReplay1071
  · intro h
    exact atomReplay1072
  · intro h
    exact atomReplay1073
  · intro h
    exact atomReplay1074
  · intro h
    exact atomReplay1075
  · intro h
    exact atomReplay1076
  · intro h
    exact atomReplay1077
  · intro h
    exact atomReplay1078
  · intro h
    exact atomReplay1079
  · intro h
    exact atomReplay1080
  · intro h
    exact atomReplay1081
  · intro h
    exact atomReplay1082
  · intro h
    exact atomReplay1083
  · intro h
    exact atomReplay1084
  · intro h
    exact atomReplay1085
  · intro h
    exact atomReplay1086
  · intro h
    exact atomReplay1087
end Frankl.CertificateFeature
