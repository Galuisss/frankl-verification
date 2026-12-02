import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part037
import Frankl.CertificateFeatureReplay.Part035
import Frankl.CertificateActiveSets.Part028
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part015
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1184_0_0j0 : SpanFeatureComponent (atomOwner ⟨1184,by decide⟩) 113 (⟨402594949,707788800,by decide,by decide⟩ : ℚ) (⟨232997,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1184_0_0v (by simp) n1184_0_0t0
private theorem n1184_0_0j1 : SpanFeatureComponent (atomOwner ⟨1184,by decide⟩) 113 (⟨402594949,707788800,by decide,by decide⟩ : ℚ) (⟨232997,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1184_0_0v (by simp) n1184_0_0t1
private theorem n1184_0_0j2 : SpanFeatureComponent (atomOwner ⟨1184,by decide⟩) 113 (⟨402594949,707788800,by decide,by decide⟩ : ℚ) (⟨232997,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1184_0_0v (by simp) n1184_0_0t2
private theorem n1184_0_0j3 : SpanFeatureComponent (atomOwner ⟨1184,by decide⟩) 113 (⟨402594949,707788800,by decide,by decide⟩ : ℚ) (⟨232997,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1184_0_0v (by simp) n1184_0_0t3
private theorem n1184_0_0j5 : SpanFeatureComponent (atomOwner ⟨1184,by decide⟩) 113 (⟨402594949,707788800,by decide,by decide⟩ : ℚ) (⟨232997,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1184_0_0v (by simp) n1184_0_0t5
private theorem n1184_0_0j6 : SpanFeatureComponent (atomOwner ⟨1184,by decide⟩) 113 (⟨402594949,707788800,by decide,by decide⟩ : ℚ) (⟨232997,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1184_0_0v (fun _ => activeSpan113) n1184_0_0t6
private theorem n1184_0_0j7 : SpanFeatureComponent (atomOwner ⟨1184,by decide⟩) 113 (⟨402594949,707788800,by decide,by decide⟩ : ℚ) (⟨232997,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1184_0_0v (by simp) n1184_0_0t7
private theorem n1184_0_0j8 : SpanFeatureComponent (atomOwner ⟨1184,by decide⟩) 113 (⟨402594949,707788800,by decide,by decide⟩ : ℚ) (⟨232997,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1184_0_0v (by simp) n1184_0_0t8
private theorem n1184_0_0j9 : SpanFeatureComponent (atomOwner ⟨1184,by decide⟩) 113 (⟨402594949,707788800,by decide,by decide⟩ : ℚ) (⟨232997,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1184_0_0v (by simp) n1184_0_0t9
private theorem n1184_2_0j10 : SpanFeatureComponent (atomOwner ⟨1184,by decide⟩) 113 (⟨402594949,707788800,by decide,by decide⟩ : ℚ) (⟨954313329,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1184_2_0v (by simp) n1184_2_0t10
private theorem n1184_2_1j10 : SpanFeatureComponent (atomOwner ⟨1184,by decide⟩) 113 (⟨954313329,1677721600,by decide,by decide⟩ : ℚ) (⟨3220855273,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1184_2_1v (by simp) n1184_2_1t10
private theorem n1184_1_0j10 : SpanFeatureComponent (atomOwner ⟨1184,by decide⟩) 113 (⟨402594949,707788800,by decide,by decide⟩ : ℚ) (⟨3220855273,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1184_2_0j10 n1184_2_1j10
private theorem n1184_2_2j10 : SpanFeatureComponent (atomOwner ⟨1184,by decide⟩) 113 (⟨3220855273,5662310400,by decide,by decide⟩ : ℚ) (⟨25767223633,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1184_2_2v (by simp) n1184_2_2t10
private theorem n1184_2_3j10 : SpanFeatureComponent (atomOwner ⟨1184,by decide⟩) 113 (⟨25767223633,45298483200,by decide,by decide⟩ : ℚ) (⟨232997,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1184_2_3v (by simp) n1184_2_3t10
private theorem n1184_1_1j10 : SpanFeatureComponent (atomOwner ⟨1184,by decide⟩) 113 (⟨3220855273,5662310400,by decide,by decide⟩ : ℚ) (⟨232997,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1184_2_2j10 n1184_2_3j10
private theorem n1184_0_0j10 : SpanFeatureComponent (atomOwner ⟨1184,by decide⟩) 113 (⟨402594949,707788800,by decide,by decide⟩ : ℚ) (⟨232997,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1184_1_0j10 n1184_1_1j10
private theorem n1184_0_0j4 : SpanFeatureComponent (atomOwner ⟨1184,by decide⟩) 113 (⟨402594949,707788800,by decide,by decide⟩ : ℚ) (⟨232997,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1184_valid endpointValue1185_valid endpointPass1184_4
theorem atomReplay1184 : Numerics.SpanFeatureBounds (atomOwner ⟨1184,by decide⟩) (atomSpan ⟨1184,by decide⟩) (atomLeft ⟨1184,by decide⟩) (atomRight ⟨1184,by decide⟩) := by
  have hs : atomSpan ⟨1184,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1184,by decide⟩ = (⟨402594949,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1184,by decide⟩ = (⟨232997,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1184_0_0j0
  · exact n1184_0_0j1
  · exact n1184_0_0j2
  · exact n1184_0_0j3
  · exact n1184_0_0j4
  · exact n1184_0_0j5
  · exact n1184_0_0j6
  · exact n1184_0_0j7
  · exact n1184_0_0j8
  · exact n1184_0_0j9
  · exact n1184_0_0j10
private theorem n1185_0_0j0 : SpanFeatureComponent (atomOwner ⟨1185,by decide⟩) 113 (⟨232997,409600,by decide,by decide⟩ : ℚ) (⟨402642467,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1185_0_0v (by simp) n1185_0_0t0
private theorem n1185_0_0j1 : SpanFeatureComponent (atomOwner ⟨1185,by decide⟩) 113 (⟨232997,409600,by decide,by decide⟩ : ℚ) (⟨402642467,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1185_0_0v (by simp) n1185_0_0t1
private theorem n1185_0_0j2 : SpanFeatureComponent (atomOwner ⟨1185,by decide⟩) 113 (⟨232997,409600,by decide,by decide⟩ : ℚ) (⟨402642467,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1185_0_0v (by simp) n1185_0_0t2
private theorem n1185_0_0j3 : SpanFeatureComponent (atomOwner ⟨1185,by decide⟩) 113 (⟨232997,409600,by decide,by decide⟩ : ℚ) (⟨402642467,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1185_0_0v (by simp) n1185_0_0t3
private theorem n1185_0_0j5 : SpanFeatureComponent (atomOwner ⟨1185,by decide⟩) 113 (⟨232997,409600,by decide,by decide⟩ : ℚ) (⟨402642467,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1185_0_0v (by simp) n1185_0_0t5
private theorem n1185_0_0j6 : SpanFeatureComponent (atomOwner ⟨1185,by decide⟩) 113 (⟨232997,409600,by decide,by decide⟩ : ℚ) (⟨402642467,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1185_0_0v (fun _ => activeSpan113) n1185_0_0t6
private theorem n1185_0_0j7 : SpanFeatureComponent (atomOwner ⟨1185,by decide⟩) 113 (⟨232997,409600,by decide,by decide⟩ : ℚ) (⟨402642467,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1185_0_0v (by simp) n1185_0_0t7
private theorem n1185_0_0j8 : SpanFeatureComponent (atomOwner ⟨1185,by decide⟩) 113 (⟨232997,409600,by decide,by decide⟩ : ℚ) (⟨402642467,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1185_0_0v (by simp) n1185_0_0t8
private theorem n1185_0_0j9 : SpanFeatureComponent (atomOwner ⟨1185,by decide⟩) 113 (⟨232997,409600,by decide,by decide⟩ : ℚ) (⟨402642467,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1185_0_0v (by simp) n1185_0_0t9
private theorem n1185_2_0j10 : SpanFeatureComponent (atomOwner ⟨1185,by decide⟩) 113 (⟨232997,409600,by decide,by decide⟩ : ℚ) (⟨25767983951,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1185_2_0v (by simp) n1185_2_0t10
private theorem n1185_2_1j10 : SpanFeatureComponent (atomOwner ⟨1185,by decide⟩) 113 (⟨25767983951,45298483200,by decide,by decide⟩ : ℚ) (⟨3221045351,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1185_2_1v (by simp) n1185_2_1t10
private theorem n1185_1_0j10 : SpanFeatureComponent (atomOwner ⟨1185,by decide⟩) 113 (⟨232997,409600,by decide,by decide⟩ : ℚ) (⟨3221045351,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1185_2_0j10 n1185_2_1j10
private theorem n1185_2_2j10 : SpanFeatureComponent (atomOwner ⟨1185,by decide⟩) 113 (⟨3221045351,5662310400,by decide,by decide⟩ : ℚ) (⟨954397807,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1185_2_2v (by simp) n1185_2_2t10
private theorem n1185_2_3j10 : SpanFeatureComponent (atomOwner ⟨1185,by decide⟩) 113 (⟨954397807,1677721600,by decide,by decide⟩ : ℚ) (⟨402642467,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1185_2_3v (by simp) n1185_2_3t10
private theorem n1185_1_1j10 : SpanFeatureComponent (atomOwner ⟨1185,by decide⟩) 113 (⟨3221045351,5662310400,by decide,by decide⟩ : ℚ) (⟨402642467,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1185_2_2j10 n1185_2_3j10
private theorem n1185_0_0j10 : SpanFeatureComponent (atomOwner ⟨1185,by decide⟩) 113 (⟨232997,409600,by decide,by decide⟩ : ℚ) (⟨402642467,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1185_1_0j10 n1185_1_1j10
private theorem n1185_0_0j4 : SpanFeatureComponent (atomOwner ⟨1185,by decide⟩) 113 (⟨232997,409600,by decide,by decide⟩ : ℚ) (⟨402642467,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1185_valid endpointValue1186_valid endpointPass1185_4
theorem atomReplay1185 : Numerics.SpanFeatureBounds (atomOwner ⟨1185,by decide⟩) (atomSpan ⟨1185,by decide⟩) (atomLeft ⟨1185,by decide⟩) (atomRight ⟨1185,by decide⟩) := by
  have hs : atomSpan ⟨1185,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1185,by decide⟩ = (⟨232997,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1185,by decide⟩ = (⟨402642467,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1185_0_0j0
  · exact n1185_0_0j1
  · exact n1185_0_0j2
  · exact n1185_0_0j3
  · exact n1185_0_0j4
  · exact n1185_0_0j5
  · exact n1185_0_0j6
  · exact n1185_0_0j7
  · exact n1185_0_0j8
  · exact n1185_0_0j9
  · exact n1185_0_0j10
private theorem n1186_0_0j0 : SpanFeatureComponent (atomOwner ⟨1186,by decide⟩) 113 (⟨402642467,707788800,by decide,by decide⟩ : ℚ) (⟨50333237,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1186_0_0v (by simp) n1186_0_0t0
private theorem n1186_0_0j1 : SpanFeatureComponent (atomOwner ⟨1186,by decide⟩) 113 (⟨402642467,707788800,by decide,by decide⟩ : ℚ) (⟨50333237,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1186_0_0v (by simp) n1186_0_0t1
private theorem n1186_0_0j2 : SpanFeatureComponent (atomOwner ⟨1186,by decide⟩) 113 (⟨402642467,707788800,by decide,by decide⟩ : ℚ) (⟨50333237,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1186_0_0v (by simp) n1186_0_0t2
private theorem n1186_0_0j3 : SpanFeatureComponent (atomOwner ⟨1186,by decide⟩) 113 (⟨402642467,707788800,by decide,by decide⟩ : ℚ) (⟨50333237,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1186_0_0v (by simp) n1186_0_0t3
private theorem n1186_0_0j5 : SpanFeatureComponent (atomOwner ⟨1186,by decide⟩) 113 (⟨402642467,707788800,by decide,by decide⟩ : ℚ) (⟨50333237,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1186_0_0v (by simp) n1186_0_0t5
private theorem n1186_0_0j6 : SpanFeatureComponent (atomOwner ⟨1186,by decide⟩) 113 (⟨402642467,707788800,by decide,by decide⟩ : ℚ) (⟨50333237,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1186_0_0v (fun _ => activeSpan113) n1186_0_0t6
private theorem n1186_0_0j7 : SpanFeatureComponent (atomOwner ⟨1186,by decide⟩) 113 (⟨402642467,707788800,by decide,by decide⟩ : ℚ) (⟨50333237,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1186_0_0v (by simp) n1186_0_0t7
private theorem n1186_0_0j8 : SpanFeatureComponent (atomOwner ⟨1186,by decide⟩) 113 (⟨402642467,707788800,by decide,by decide⟩ : ℚ) (⟨50333237,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1186_0_0v (by simp) n1186_0_0t8
private theorem n1186_0_0j9 : SpanFeatureComponent (atomOwner ⟨1186,by decide⟩) 113 (⟨402642467,707788800,by decide,by decide⟩ : ℚ) (⟨50333237,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1186_0_0v (by simp) n1186_0_0t9
private theorem n1186_2_0j10 : SpanFeatureComponent (atomOwner ⟨1186,by decide⟩) 113 (⟨402642467,707788800,by decide,by decide⟩ : ℚ) (⟨25769494099,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1186_2_0v (by simp) n1186_2_0t10
private theorem n1186_2_1j10 : SpanFeatureComponent (atomOwner ⟨1186,by decide⟩) 113 (⟨25769494099,45298483200,by decide,by decide⟩ : ℚ) (⟨119304951,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1186_2_1v (by simp) n1186_2_1t10
private theorem n1186_1_0j10 : SpanFeatureComponent (atomOwner ⟨1186,by decide⟩) 113 (⟨402642467,707788800,by decide,by decide⟩ : ℚ) (⟨119304951,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1186_2_0j10 n1186_2_1j10
private theorem n1186_2_2j10 : SpanFeatureComponent (atomOwner ⟨1186,by decide⟩) 113 (⟨119304951,209715200,by decide,by decide⟩ : ℚ) (⟨25770243833,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1186_2_2v (by simp) n1186_2_2t10
private theorem n1186_2_3j10 : SpanFeatureComponent (atomOwner ⟨1186,by decide⟩) 113 (⟨25770243833,45298483200,by decide,by decide⟩ : ℚ) (⟨50333237,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1186_2_3v (by simp) n1186_2_3t10
private theorem n1186_1_1j10 : SpanFeatureComponent (atomOwner ⟨1186,by decide⟩) 113 (⟨119304951,209715200,by decide,by decide⟩ : ℚ) (⟨50333237,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1186_2_2j10 n1186_2_3j10
private theorem n1186_0_0j10 : SpanFeatureComponent (atomOwner ⟨1186,by decide⟩) 113 (⟨402642467,707788800,by decide,by decide⟩ : ℚ) (⟨50333237,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1186_1_0j10 n1186_1_1j10
private theorem n1186_0_0j4 : SpanFeatureComponent (atomOwner ⟨1186,by decide⟩) 113 (⟨402642467,707788800,by decide,by decide⟩ : ℚ) (⟨50333237,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1186_valid endpointValue1187_valid endpointPass1186_4
theorem atomReplay1186 : Numerics.SpanFeatureBounds (atomOwner ⟨1186,by decide⟩) (atomSpan ⟨1186,by decide⟩) (atomLeft ⟨1186,by decide⟩) (atomRight ⟨1186,by decide⟩) := by
  have hs : atomSpan ⟨1186,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1186,by decide⟩ = (⟨402642467,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1186,by decide⟩ = (⟨50333237,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1186_0_0j0
  · exact n1186_0_0j1
  · exact n1186_0_0j2
  · exact n1186_0_0j3
  · exact n1186_0_0j4
  · exact n1186_0_0j5
  · exact n1186_0_0j6
  · exact n1186_0_0j7
  · exact n1186_0_0j8
  · exact n1186_0_0j9
  · exact n1186_0_0j10
private theorem n1187_0_0j0 : SpanFeatureComponent (atomOwner ⟨1187,by decide⟩) 113 (⟨50333237,88473600,by decide,by decide⟩ : ℚ) (⟨14914411,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1187_0_0v (by simp) n1187_0_0t0
private theorem n1187_0_0j1 : SpanFeatureComponent (atomOwner ⟨1187,by decide⟩) 113 (⟨50333237,88473600,by decide,by decide⟩ : ℚ) (⟨14914411,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1187_0_0v (by simp) n1187_0_0t1
private theorem n1187_0_0j2 : SpanFeatureComponent (atomOwner ⟨1187,by decide⟩) 113 (⟨50333237,88473600,by decide,by decide⟩ : ℚ) (⟨14914411,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1187_0_0v (by simp) n1187_0_0t2
private theorem n1187_0_0j3 : SpanFeatureComponent (atomOwner ⟨1187,by decide⟩) 113 (⟨50333237,88473600,by decide,by decide⟩ : ℚ) (⟨14914411,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1187_0_0v (by simp) n1187_0_0t3
private theorem n1187_0_0j5 : SpanFeatureComponent (atomOwner ⟨1187,by decide⟩) 113 (⟨50333237,88473600,by decide,by decide⟩ : ℚ) (⟨14914411,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1187_0_0v (by simp) n1187_0_0t5
private theorem n1187_0_0j6 : SpanFeatureComponent (atomOwner ⟨1187,by decide⟩) 113 (⟨50333237,88473600,by decide,by decide⟩ : ℚ) (⟨14914411,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1187_0_0v (fun _ => activeSpan113) n1187_0_0t6
private theorem n1187_0_0j7 : SpanFeatureComponent (atomOwner ⟨1187,by decide⟩) 113 (⟨50333237,88473600,by decide,by decide⟩ : ℚ) (⟨14914411,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1187_0_0v (by simp) n1187_0_0t7
private theorem n1187_0_0j8 : SpanFeatureComponent (atomOwner ⟨1187,by decide⟩) 113 (⟨50333237,88473600,by decide,by decide⟩ : ℚ) (⟨14914411,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1187_0_0v (by simp) n1187_0_0t8
private theorem n1187_0_0j9 : SpanFeatureComponent (atomOwner ⟨1187,by decide⟩) 113 (⟨50333237,88473600,by decide,by decide⟩ : ℚ) (⟨14914411,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1187_0_0v (by simp) n1187_0_0t9
private theorem n1187_2_0j10 : SpanFeatureComponent (atomOwner ⟨1187,by decide⟩) 113 (⟨50333237,88473600,by decide,by decide⟩ : ℚ) (⟨954481109,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1187_2_0v (by simp) n1187_2_0t10
private theorem n1187_2_1j10 : SpanFeatureComponent (atomOwner ⟨1187,by decide⟩) 113 (⟨954481109,1677721600,by decide,by decide⟩ : ℚ) (⟨3221420203,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1187_2_1v (by simp) n1187_2_1t10
private theorem n1187_1_0j10 : SpanFeatureComponent (atomOwner ⟨1187,by decide⟩) 113 (⟨50333237,88473600,by decide,by decide⟩ : ℚ) (⟨3221420203,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1187_2_0j10 n1187_2_1j10
private theorem n1187_2_2j10 : SpanFeatureComponent (atomOwner ⟨1187,by decide⟩) 113 (⟨3221420203,5662310400,by decide,by decide⟩ : ℚ) (⟨25771732381,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1187_2_2v (by simp) n1187_2_2t10
private theorem n1187_2_3j10 : SpanFeatureComponent (atomOwner ⟨1187,by decide⟩) 113 (⟨25771732381,45298483200,by decide,by decide⟩ : ℚ) (⟨14914411,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1187_2_3v (by simp) n1187_2_3t10
private theorem n1187_1_1j10 : SpanFeatureComponent (atomOwner ⟨1187,by decide⟩) 113 (⟨3221420203,5662310400,by decide,by decide⟩ : ℚ) (⟨14914411,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1187_2_2j10 n1187_2_3j10
private theorem n1187_0_0j10 : SpanFeatureComponent (atomOwner ⟨1187,by decide⟩) 113 (⟨50333237,88473600,by decide,by decide⟩ : ℚ) (⟨14914411,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1187_1_0j10 n1187_1_1j10
private theorem n1187_0_0j4 : SpanFeatureComponent (atomOwner ⟨1187,by decide⟩) 113 (⟨50333237,88473600,by decide,by decide⟩ : ℚ) (⟨14914411,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1187_valid endpointValue1188_valid endpointPass1187_4
theorem atomReplay1187 : Numerics.SpanFeatureBounds (atomOwner ⟨1187,by decide⟩) (atomSpan ⟨1187,by decide⟩) (atomLeft ⟨1187,by decide⟩) (atomRight ⟨1187,by decide⟩) := by
  have hs : atomSpan ⟨1187,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1187,by decide⟩ = (⟨50333237,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1187,by decide⟩ = (⟨14914411,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1187_0_0j0
  · exact n1187_0_0j1
  · exact n1187_0_0j2
  · exact n1187_0_0j3
  · exact n1187_0_0j4
  · exact n1187_0_0j5
  · exact n1187_0_0j6
  · exact n1187_0_0j7
  · exact n1187_0_0j8
  · exact n1187_0_0j9
  · exact n1187_0_0j10
private theorem n1188_0_0j0 : SpanFeatureComponent (atomOwner ⟨1188,by decide⟩) 113 (⟨14914411,26214400,by decide,by decide⟩ : ℚ) (⟨786547,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1188_0_0v (by simp) n1188_0_0t0
private theorem n1188_0_0j1 : SpanFeatureComponent (atomOwner ⟨1188,by decide⟩) 113 (⟨14914411,26214400,by decide,by decide⟩ : ℚ) (⟨786547,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1188_0_0v (by simp) n1188_0_0t1
private theorem n1188_0_0j2 : SpanFeatureComponent (atomOwner ⟨1188,by decide⟩) 113 (⟨14914411,26214400,by decide,by decide⟩ : ℚ) (⟨786547,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1188_0_0v (by simp) n1188_0_0t2
private theorem n1188_0_0j3 : SpanFeatureComponent (atomOwner ⟨1188,by decide⟩) 113 (⟨14914411,26214400,by decide,by decide⟩ : ℚ) (⟨786547,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1188_0_0v (by simp) n1188_0_0t3
private theorem n1188_0_0j5 : SpanFeatureComponent (atomOwner ⟨1188,by decide⟩) 113 (⟨14914411,26214400,by decide,by decide⟩ : ℚ) (⟨786547,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1188_0_0v (by simp) n1188_0_0t5
private theorem n1188_0_0j6 : SpanFeatureComponent (atomOwner ⟨1188,by decide⟩) 113 (⟨14914411,26214400,by decide,by decide⟩ : ℚ) (⟨786547,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1188_0_0v (fun _ => activeSpan113) n1188_0_0t6
private theorem n1188_0_0j7 : SpanFeatureComponent (atomOwner ⟨1188,by decide⟩) 113 (⟨14914411,26214400,by decide,by decide⟩ : ℚ) (⟨786547,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1188_0_0v (by simp) n1188_0_0t7
private theorem n1188_0_0j8 : SpanFeatureComponent (atomOwner ⟨1188,by decide⟩) 113 (⟨14914411,26214400,by decide,by decide⟩ : ℚ) (⟨786547,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1188_0_0v (by simp) n1188_0_0t8
private theorem n1188_0_0j9 : SpanFeatureComponent (atomOwner ⟨1188,by decide⟩) 113 (⟨14914411,26214400,by decide,by decide⟩ : ℚ) (⟨786547,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1188_0_0v (by simp) n1188_0_0t9
private theorem n1188_2_0j10 : SpanFeatureComponent (atomOwner ⟨1188,by decide⟩) 113 (⟨14914411,26214400,by decide,by decide⟩ : ℚ) (⟨25772471099,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1188_2_0v (by simp) n1188_2_0t10
private theorem n1188_2_1j10 : SpanFeatureComponent (atomOwner ⟨1188,by decide⟩) 113 (⟨25772471099,45298483200,by decide,by decide⟩ : ℚ) (⟨3221604881,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1188_2_1v (by simp) n1188_2_1t10
private theorem n1188_1_0j10 : SpanFeatureComponent (atomOwner ⟨1188,by decide⟩) 113 (⟨14914411,26214400,by decide,by decide⟩ : ℚ) (⟨3221604881,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1188_2_0j10 n1188_2_1j10
private theorem n1188_2_2j10 : SpanFeatureComponent (atomOwner ⟨1188,by decide⟩) 113 (⟨3221604881,5662310400,by decide,by decide⟩ : ℚ) (⟨954563187,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1188_2_2v (by simp) n1188_2_2t10
private theorem n1188_2_3j10 : SpanFeatureComponent (atomOwner ⟨1188,by decide⟩) 113 (⟨954563187,1677721600,by decide,by decide⟩ : ℚ) (⟨786547,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1188_2_3v (by simp) n1188_2_3t10
private theorem n1188_1_1j10 : SpanFeatureComponent (atomOwner ⟨1188,by decide⟩) 113 (⟨3221604881,5662310400,by decide,by decide⟩ : ℚ) (⟨786547,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1188_2_2j10 n1188_2_3j10
private theorem n1188_0_0j10 : SpanFeatureComponent (atomOwner ⟨1188,by decide⟩) 113 (⟨14914411,26214400,by decide,by decide⟩ : ℚ) (⟨786547,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1188_1_0j10 n1188_1_1j10
private theorem n1188_0_0j4 : SpanFeatureComponent (atomOwner ⟨1188,by decide⟩) 113 (⟨14914411,26214400,by decide,by decide⟩ : ℚ) (⟨786547,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1188_valid endpointValue1189_valid endpointPass1188_4
theorem atomReplay1188 : Numerics.SpanFeatureBounds (atomOwner ⟨1188,by decide⟩) (atomSpan ⟨1188,by decide⟩) (atomLeft ⟨1188,by decide⟩) (atomRight ⟨1188,by decide⟩) := by
  have hs : atomSpan ⟨1188,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1188,by decide⟩ = (⟨14914411,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1188,by decide⟩ = (⟨786547,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1188_0_0j0
  · exact n1188_0_0j1
  · exact n1188_0_0j2
  · exact n1188_0_0j3
  · exact n1188_0_0j4
  · exact n1188_0_0j5
  · exact n1188_0_0j6
  · exact n1188_0_0j7
  · exact n1188_0_0j8
  · exact n1188_0_0j9
  · exact n1188_0_0j10
private theorem n1189_0_0j0 : SpanFeatureComponent (atomOwner ⟨1189,by decide⟩) 113 (⟨786547,1382400,by decide,by decide⟩ : ℚ) (⟨402734791,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1189_0_0v (by simp) n1189_0_0t0
private theorem n1189_0_0j1 : SpanFeatureComponent (atomOwner ⟨1189,by decide⟩) 113 (⟨786547,1382400,by decide,by decide⟩ : ℚ) (⟨402734791,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1189_0_0v (by simp) n1189_0_0t1
private theorem n1189_0_0j2 : SpanFeatureComponent (atomOwner ⟨1189,by decide⟩) 113 (⟨786547,1382400,by decide,by decide⟩ : ℚ) (⟨402734791,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1189_0_0v (by simp) n1189_0_0t2
private theorem n1189_0_0j3 : SpanFeatureComponent (atomOwner ⟨1189,by decide⟩) 113 (⟨786547,1382400,by decide,by decide⟩ : ℚ) (⟨402734791,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1189_0_0v (by simp) n1189_0_0t3
private theorem n1189_0_0j5 : SpanFeatureComponent (atomOwner ⟨1189,by decide⟩) 113 (⟨786547,1382400,by decide,by decide⟩ : ℚ) (⟨402734791,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1189_0_0v (by simp) n1189_0_0t5
private theorem n1189_0_0j6 : SpanFeatureComponent (atomOwner ⟨1189,by decide⟩) 113 (⟨786547,1382400,by decide,by decide⟩ : ℚ) (⟨402734791,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1189_0_0v (fun _ => activeSpan113) n1189_0_0t6
private theorem n1189_0_0j7 : SpanFeatureComponent (atomOwner ⟨1189,by decide⟩) 113 (⟨786547,1382400,by decide,by decide⟩ : ℚ) (⟨402734791,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1189_0_0v (by simp) n1189_0_0t7
private theorem n1189_0_0j8 : SpanFeatureComponent (atomOwner ⟨1189,by decide⟩) 113 (⟨786547,1382400,by decide,by decide⟩ : ℚ) (⟨402734791,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1189_0_0v (by simp) n1189_0_0t8
private theorem n1189_0_0j9 : SpanFeatureComponent (atomOwner ⟨1189,by decide⟩) 113 (⟨786547,1382400,by decide,by decide⟩ : ℚ) (⟨402734791,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1189_0_0v (by simp) n1189_0_0t9
private theorem n1189_2_0j10 : SpanFeatureComponent (atomOwner ⟨1189,by decide⟩) 113 (⟨786547,1382400,by decide,by decide⟩ : ℚ) (⟨25773937183,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1189_2_0v (by simp) n1189_2_0t10
private theorem n1189_2_1j10 : SpanFeatureComponent (atomOwner ⟨1189,by decide⟩) 113 (⟨25773937183,45298483200,by decide,by decide⟩ : ℚ) (⟨119325469,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1189_2_1v (by simp) n1189_2_1t10
private theorem n1189_1_0j10 : SpanFeatureComponent (atomOwner ⟨1189,by decide⟩) 113 (⟨786547,1382400,by decide,by decide⟩ : ℚ) (⟨119325469,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1189_2_0j10 n1189_2_1j10
private theorem n1189_2_2j10 : SpanFeatureComponent (atomOwner ⟨1189,by decide⟩) 113 (⟨119325469,209715200,by decide,by decide⟩ : ℚ) (⟨25774664453,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1189_2_2v (by simp) n1189_2_2t10
private theorem n1189_2_3j10 : SpanFeatureComponent (atomOwner ⟨1189,by decide⟩) 113 (⟨25774664453,45298483200,by decide,by decide⟩ : ℚ) (⟨402734791,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1189_2_3v (by simp) n1189_2_3t10
private theorem n1189_1_1j10 : SpanFeatureComponent (atomOwner ⟨1189,by decide⟩) 113 (⟨119325469,209715200,by decide,by decide⟩ : ℚ) (⟨402734791,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1189_2_2j10 n1189_2_3j10
private theorem n1189_0_0j10 : SpanFeatureComponent (atomOwner ⟨1189,by decide⟩) 113 (⟨786547,1382400,by decide,by decide⟩ : ℚ) (⟨402734791,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1189_1_0j10 n1189_1_1j10
private theorem n1189_0_0j4 : SpanFeatureComponent (atomOwner ⟨1189,by decide⟩) 113 (⟨786547,1382400,by decide,by decide⟩ : ℚ) (⟨402734791,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1189_valid endpointValue1190_valid endpointPass1189_4
theorem atomReplay1189 : Numerics.SpanFeatureBounds (atomOwner ⟨1189,by decide⟩) (atomSpan ⟨1189,by decide⟩) (atomLeft ⟨1189,by decide⟩) (atomRight ⟨1189,by decide⟩) := by
  have hs : atomSpan ⟨1189,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1189,by decide⟩ = (⟨786547,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1189,by decide⟩ = (⟨402734791,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1189_0_0j0
  · exact n1189_0_0j1
  · exact n1189_0_0j2
  · exact n1189_0_0j3
  · exact n1189_0_0j4
  · exact n1189_0_0j5
  · exact n1189_0_0j6
  · exact n1189_0_0j7
  · exact n1189_0_0j8
  · exact n1189_0_0j9
  · exact n1189_0_0j10
private theorem n1190_0_0j0 : SpanFeatureComponent (atomOwner ⟨1190,by decide⟩) 113 (⟨402734791,707788800,by decide,by decide⟩ : ℚ) (⟨1864617,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1190_0_0v (by simp) n1190_0_0t0
private theorem n1190_0_0j1 : SpanFeatureComponent (atomOwner ⟨1190,by decide⟩) 113 (⟨402734791,707788800,by decide,by decide⟩ : ℚ) (⟨1864617,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1190_0_0v (by simp) n1190_0_0t1
private theorem n1190_0_0j2 : SpanFeatureComponent (atomOwner ⟨1190,by decide⟩) 113 (⟨402734791,707788800,by decide,by decide⟩ : ℚ) (⟨1864617,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1190_0_0v (by simp) n1190_0_0t2
private theorem n1190_0_0j3 : SpanFeatureComponent (atomOwner ⟨1190,by decide⟩) 113 (⟨402734791,707788800,by decide,by decide⟩ : ℚ) (⟨1864617,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1190_0_0v (by simp) n1190_0_0t3
private theorem n1190_0_0j5 : SpanFeatureComponent (atomOwner ⟨1190,by decide⟩) 113 (⟨402734791,707788800,by decide,by decide⟩ : ℚ) (⟨1864617,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1190_0_0v (by simp) n1190_0_0t5
private theorem n1190_0_0j6 : SpanFeatureComponent (atomOwner ⟨1190,by decide⟩) 113 (⟨402734791,707788800,by decide,by decide⟩ : ℚ) (⟨1864617,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1190_0_0v (fun _ => activeSpan113) n1190_0_0t6
private theorem n1190_0_0j7 : SpanFeatureComponent (atomOwner ⟨1190,by decide⟩) 113 (⟨402734791,707788800,by decide,by decide⟩ : ℚ) (⟨1864617,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1190_0_0v (by simp) n1190_0_0t7
private theorem n1190_0_0j8 : SpanFeatureComponent (atomOwner ⟨1190,by decide⟩) 113 (⟨402734791,707788800,by decide,by decide⟩ : ℚ) (⟨1864617,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1190_0_0v (by simp) n1190_0_0t8
private theorem n1190_0_0j9 : SpanFeatureComponent (atomOwner ⟨1190,by decide⟩) 113 (⟨402734791,707788800,by decide,by decide⟩ : ℚ) (⟨1864617,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1190_0_0v (by simp) n1190_0_0t9
private theorem n1190_2_0j10 : SpanFeatureComponent (atomOwner ⟨1190,by decide⟩) 113 (⟨402734791,707788800,by decide,by decide⟩ : ℚ) (⟨954643993,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1190_2_0v (by simp) n1190_2_0t10
private theorem n1190_2_1j10 : SpanFeatureComponent (atomOwner ⟨1190,by decide⟩) 113 (⟨954643993,1677721600,by decide,by decide⟩ : ℚ) (⟨3221968501,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1190_2_1v (by simp) n1190_2_1t10
private theorem n1190_1_0j10 : SpanFeatureComponent (atomOwner ⟨1190,by decide⟩) 113 (⟨402734791,707788800,by decide,by decide⟩ : ℚ) (⟨3221968501,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1190_2_0j10 n1190_2_1j10
private theorem n1190_2_2j10 : SpanFeatureComponent (atomOwner ⟨1190,by decide⟩) 113 (⟨3221968501,5662310400,by decide,by decide⟩ : ℚ) (⟨25776107209,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1190_2_2v (by simp) n1190_2_2t10
private theorem n1190_2_3j10 : SpanFeatureComponent (atomOwner ⟨1190,by decide⟩) 113 (⟨25776107209,45298483200,by decide,by decide⟩ : ℚ) (⟨1864617,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1190_2_3v (by simp) n1190_2_3t10
private theorem n1190_1_1j10 : SpanFeatureComponent (atomOwner ⟨1190,by decide⟩) 113 (⟨3221968501,5662310400,by decide,by decide⟩ : ℚ) (⟨1864617,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1190_2_2j10 n1190_2_3j10
private theorem n1190_0_0j10 : SpanFeatureComponent (atomOwner ⟨1190,by decide⟩) 113 (⟨402734791,707788800,by decide,by decide⟩ : ℚ) (⟨1864617,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1190_1_0j10 n1190_1_1j10
private theorem n1190_0_0j4 : SpanFeatureComponent (atomOwner ⟨1190,by decide⟩) 113 (⟨402734791,707788800,by decide,by decide⟩ : ℚ) (⟨1864617,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1190_valid endpointValue1191_valid endpointPass1190_4
theorem atomReplay1190 : Numerics.SpanFeatureBounds (atomOwner ⟨1190,by decide⟩) (atomSpan ⟨1190,by decide⟩) (atomLeft ⟨1190,by decide⟩) (atomRight ⟨1190,by decide⟩) := by
  have hs : atomSpan ⟨1190,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1190,by decide⟩ = (⟨402734791,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1190,by decide⟩ = (⟨1864617,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1190_0_0j0
  · exact n1190_0_0j1
  · exact n1190_0_0j2
  · exact n1190_0_0j3
  · exact n1190_0_0j4
  · exact n1190_0_0j5
  · exact n1190_0_0j6
  · exact n1190_0_0j7
  · exact n1190_0_0j8
  · exact n1190_0_0j9
  · exact n1190_0_0j10
private theorem n1191_0_0j0 : SpanFeatureComponent (atomOwner ⟨1191,by decide⟩) 113 (⟨1864617,3276800,by decide,by decide⟩ : ℚ) (⟨402779501,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1191_0_0v (by simp) n1191_0_0t0
private theorem n1191_0_0j1 : SpanFeatureComponent (atomOwner ⟨1191,by decide⟩) 113 (⟨1864617,3276800,by decide,by decide⟩ : ℚ) (⟨402779501,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1191_0_0v (by simp) n1191_0_0t1
private theorem n1191_0_0j2 : SpanFeatureComponent (atomOwner ⟨1191,by decide⟩) 113 (⟨1864617,3276800,by decide,by decide⟩ : ℚ) (⟨402779501,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1191_0_0v (by simp) n1191_0_0t2
private theorem n1191_0_0j3 : SpanFeatureComponent (atomOwner ⟨1191,by decide⟩) 113 (⟨1864617,3276800,by decide,by decide⟩ : ℚ) (⟨402779501,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1191_0_0v (by simp) n1191_0_0t3
private theorem n1191_0_0j5 : SpanFeatureComponent (atomOwner ⟨1191,by decide⟩) 113 (⟨1864617,3276800,by decide,by decide⟩ : ℚ) (⟨402779501,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1191_0_0v (by simp) n1191_0_0t5
private theorem n1191_0_0j6 : SpanFeatureComponent (atomOwner ⟨1191,by decide⟩) 113 (⟨1864617,3276800,by decide,by decide⟩ : ℚ) (⟨402779501,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1191_0_0v (fun _ => activeSpan113) n1191_0_0t6
private theorem n1191_0_0j7 : SpanFeatureComponent (atomOwner ⟨1191,by decide⟩) 113 (⟨1864617,3276800,by decide,by decide⟩ : ℚ) (⟨402779501,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1191_0_0v (by simp) n1191_0_0t7
private theorem n1191_0_0j8 : SpanFeatureComponent (atomOwner ⟨1191,by decide⟩) 113 (⟨1864617,3276800,by decide,by decide⟩ : ℚ) (⟨402779501,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1191_0_0v (by simp) n1191_0_0t8
private theorem n1191_0_0j9 : SpanFeatureComponent (atomOwner ⟨1191,by decide⟩) 113 (⟨1864617,3276800,by decide,by decide⟩ : ℚ) (⟨402779501,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1191_0_0v (by simp) n1191_0_0t9
private theorem n1191_2_0j10 : SpanFeatureComponent (atomOwner ⟨1191,by decide⟩) 113 (⟨1864617,3276800,by decide,by decide⟩ : ℚ) (⟨25776822599,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1191_2_0v (by simp) n1191_2_0t10
private theorem n1191_2_1j10 : SpanFeatureComponent (atomOwner ⟨1191,by decide⟩) 113 (⟨25776822599,45298483200,by decide,by decide⟩ : ℚ) (⟨3222147347,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1191_2_1v (by simp) n1191_2_1t10
private theorem n1191_1_0j10 : SpanFeatureComponent (atomOwner ⟨1191,by decide⟩) 113 (⟨1864617,3276800,by decide,by decide⟩ : ℚ) (⟨3222147347,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1191_2_0j10 n1191_2_1j10
private theorem n1191_2_2j10 : SpanFeatureComponent (atomOwner ⟨1191,by decide⟩) 113 (⟨3222147347,5662310400,by decide,by decide⟩ : ℚ) (⟨954723479,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1191_2_2v (by simp) n1191_2_2t10
private theorem n1191_2_3j10 : SpanFeatureComponent (atomOwner ⟨1191,by decide⟩) 113 (⟨954723479,1677721600,by decide,by decide⟩ : ℚ) (⟨402779501,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1191_2_3v (by simp) n1191_2_3t10
private theorem n1191_1_1j10 : SpanFeatureComponent (atomOwner ⟨1191,by decide⟩) 113 (⟨3222147347,5662310400,by decide,by decide⟩ : ℚ) (⟨402779501,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1191_2_2j10 n1191_2_3j10
private theorem n1191_0_0j10 : SpanFeatureComponent (atomOwner ⟨1191,by decide⟩) 113 (⟨1864617,3276800,by decide,by decide⟩ : ℚ) (⟨402779501,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1191_1_0j10 n1191_1_1j10
private theorem n1191_0_0j4 : SpanFeatureComponent (atomOwner ⟨1191,by decide⟩) 113 (⟨1864617,3276800,by decide,by decide⟩ : ℚ) (⟨402779501,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1191_valid endpointValue1192_valid endpointPass1191_4
theorem atomReplay1191 : Numerics.SpanFeatureBounds (atomOwner ⟨1191,by decide⟩) (atomSpan ⟨1191,by decide⟩) (atomLeft ⟨1191,by decide⟩) (atomRight ⟨1191,by decide⟩) := by
  have hs : atomSpan ⟨1191,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1191,by decide⟩ = (⟨1864617,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1191,by decide⟩ = (⟨402779501,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1191_0_0j0
  · exact n1191_0_0j1
  · exact n1191_0_0j2
  · exact n1191_0_0j3
  · exact n1191_0_0j4
  · exact n1191_0_0j5
  · exact n1191_0_0j6
  · exact n1191_0_0j7
  · exact n1191_0_0j8
  · exact n1191_0_0j9
  · exact n1191_0_0j10
private theorem n1192_0_0j0 : SpanFeatureComponent (atomOwner ⟨1192,by decide⟩) 113 (⟨402779501,707788800,by decide,by decide⟩ : ℚ) (⟨6293773,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1192_0_0v (by simp) n1192_0_0t0
private theorem n1192_0_0j1 : SpanFeatureComponent (atomOwner ⟨1192,by decide⟩) 113 (⟨402779501,707788800,by decide,by decide⟩ : ℚ) (⟨6293773,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1192_0_0v (by simp) n1192_0_0t1
private theorem n1192_0_0j2 : SpanFeatureComponent (atomOwner ⟨1192,by decide⟩) 113 (⟨402779501,707788800,by decide,by decide⟩ : ℚ) (⟨6293773,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1192_0_0v (by simp) n1192_0_0t2
private theorem n1192_0_0j3 : SpanFeatureComponent (atomOwner ⟨1192,by decide⟩) 113 (⟨402779501,707788800,by decide,by decide⟩ : ℚ) (⟨6293773,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1192_0_0v (by simp) n1192_0_0t3
private theorem n1192_0_0j5 : SpanFeatureComponent (atomOwner ⟨1192,by decide⟩) 113 (⟨402779501,707788800,by decide,by decide⟩ : ℚ) (⟨6293773,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1192_0_0v (by simp) n1192_0_0t5
private theorem n1192_0_0j6 : SpanFeatureComponent (atomOwner ⟨1192,by decide⟩) 113 (⟨402779501,707788800,by decide,by decide⟩ : ℚ) (⟨6293773,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1192_0_0v (fun _ => activeSpan113) n1192_0_0t6
private theorem n1192_0_0j7 : SpanFeatureComponent (atomOwner ⟨1192,by decide⟩) 113 (⟨402779501,707788800,by decide,by decide⟩ : ℚ) (⟨6293773,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1192_0_0v (by simp) n1192_0_0t7
private theorem n1192_0_0j8 : SpanFeatureComponent (atomOwner ⟨1192,by decide⟩) 113 (⟨402779501,707788800,by decide,by decide⟩ : ℚ) (⟨6293773,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1192_0_0v (by simp) n1192_0_0t8
private theorem n1192_0_0j9 : SpanFeatureComponent (atomOwner ⟨1192,by decide⟩) 113 (⟨402779501,707788800,by decide,by decide⟩ : ℚ) (⟨6293773,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1192_0_0v (by simp) n1192_0_0t9
private theorem n1192_2_0j10 : SpanFeatureComponent (atomOwner ⟨1192,by decide⟩) 113 (⟨402779501,707788800,by decide,by decide⟩ : ℚ) (⟨25778241163,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1192_2_0v (by simp) n1192_2_0t10
private theorem n1192_2_1j10 : SpanFeatureComponent (atomOwner ⟨1192,by decide⟩) 113 (⟨25778241163,45298483200,by decide,by decide⟩ : ℚ) (⟨119345339,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1192_2_1v (by simp) n1192_2_1t10
private theorem n1192_1_0j10 : SpanFeatureComponent (atomOwner ⟨1192,by decide⟩) 113 (⟨402779501,707788800,by decide,by decide⟩ : ℚ) (⟨119345339,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1192_2_0j10 n1192_2_1j10
private theorem n1192_2_2j10 : SpanFeatureComponent (atomOwner ⟨1192,by decide⟩) 113 (⟨119345339,209715200,by decide,by decide⟩ : ℚ) (⟨25778944241,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1192_2_2v (by simp) n1192_2_2t10
private theorem n1192_2_3j10 : SpanFeatureComponent (atomOwner ⟨1192,by decide⟩) 113 (⟨25778944241,45298483200,by decide,by decide⟩ : ℚ) (⟨6293773,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1192_2_3v (by simp) n1192_2_3t10
private theorem n1192_1_1j10 : SpanFeatureComponent (atomOwner ⟨1192,by decide⟩) 113 (⟨119345339,209715200,by decide,by decide⟩ : ℚ) (⟨6293773,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1192_2_2j10 n1192_2_3j10
private theorem n1192_0_0j10 : SpanFeatureComponent (atomOwner ⟨1192,by decide⟩) 113 (⟨402779501,707788800,by decide,by decide⟩ : ℚ) (⟨6293773,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1192_1_0j10 n1192_1_1j10
private theorem n1192_0_0j4 : SpanFeatureComponent (atomOwner ⟨1192,by decide⟩) 113 (⟨402779501,707788800,by decide,by decide⟩ : ℚ) (⟨6293773,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1192_valid endpointValue1193_valid endpointPass1192_4
theorem atomReplay1192 : Numerics.SpanFeatureBounds (atomOwner ⟨1192,by decide⟩) (atomSpan ⟨1192,by decide⟩) (atomLeft ⟨1192,by decide⟩) (atomRight ⟨1192,by decide⟩) := by
  have hs : atomSpan ⟨1192,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1192,by decide⟩ = (⟨402779501,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1192,by decide⟩ = (⟨6293773,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1192_0_0j0
  · exact n1192_0_0j1
  · exact n1192_0_0j2
  · exact n1192_0_0j3
  · exact n1192_0_0j4
  · exact n1192_0_0j5
  · exact n1192_0_0j6
  · exact n1192_0_0j7
  · exact n1192_0_0j8
  · exact n1192_0_0j9
  · exact n1192_0_0j10
private theorem n1193_0_0j0 : SpanFeatureComponent (atomOwner ⟨1193,by decide⟩) 113 (⟨6293773,11059200,by decide,by decide⟩ : ℚ) (⟨14919377,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1193_0_0v (by simp) n1193_0_0t0
private theorem n1193_0_0j1 : SpanFeatureComponent (atomOwner ⟨1193,by decide⟩) 113 (⟨6293773,11059200,by decide,by decide⟩ : ℚ) (⟨14919377,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1193_0_0v (by simp) n1193_0_0t1
private theorem n1193_0_0j2 : SpanFeatureComponent (atomOwner ⟨1193,by decide⟩) 113 (⟨6293773,11059200,by decide,by decide⟩ : ℚ) (⟨14919377,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1193_0_0v (by simp) n1193_0_0t2
private theorem n1193_0_0j3 : SpanFeatureComponent (atomOwner ⟨1193,by decide⟩) 113 (⟨6293773,11059200,by decide,by decide⟩ : ℚ) (⟨14919377,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1193_0_0v (by simp) n1193_0_0t3
private theorem n1193_0_0j5 : SpanFeatureComponent (atomOwner ⟨1193,by decide⟩) 113 (⟨6293773,11059200,by decide,by decide⟩ : ℚ) (⟨14919377,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1193_0_0v (by simp) n1193_0_0t5
private theorem n1193_0_0j6 : SpanFeatureComponent (atomOwner ⟨1193,by decide⟩) 113 (⟨6293773,11059200,by decide,by decide⟩ : ℚ) (⟨14919377,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1193_0_0v (fun _ => activeSpan113) n1193_0_0t6
private theorem n1193_0_0j7 : SpanFeatureComponent (atomOwner ⟨1193,by decide⟩) 113 (⟨6293773,11059200,by decide,by decide⟩ : ℚ) (⟨14919377,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1193_0_0v (by simp) n1193_0_0t7
private theorem n1193_0_0j8 : SpanFeatureComponent (atomOwner ⟨1193,by decide⟩) 113 (⟨6293773,11059200,by decide,by decide⟩ : ℚ) (⟨14919377,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1193_0_0v (by simp) n1193_0_0t8
private theorem n1193_0_0j9 : SpanFeatureComponent (atomOwner ⟨1193,by decide⟩) 113 (⟨6293773,11059200,by decide,by decide⟩ : ℚ) (⟨14919377,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1193_0_0v (by simp) n1193_0_0t9
private theorem n1193_2_0j10 : SpanFeatureComponent (atomOwner ⟨1193,by decide⟩) 113 (⟨6293773,11059200,by decide,by decide⟩ : ℚ) (⟨954801597,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1193_2_0v (by simp) n1193_2_0t10
private theorem n1193_2_1j10 : SpanFeatureComponent (atomOwner ⟨1193,by decide⟩) 113 (⟨954801597,1677721600,by decide,by decide⟩ : ℚ) (⟨3222498871,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1193_2_1v (by simp) n1193_2_1t10
private theorem n1193_1_0j10 : SpanFeatureComponent (atomOwner ⟨1193,by decide⟩) 113 (⟨6293773,11059200,by decide,by decide⟩ : ℚ) (⟨3222498871,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1193_2_0j10 n1193_2_1j10
private theorem n1193_2_2j10 : SpanFeatureComponent (atomOwner ⟨1193,by decide⟩) 113 (⟨3222498871,5662310400,by decide,by decide⟩ : ℚ) (⟨25780337749,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1193_2_2v (by simp) n1193_2_2t10
private theorem n1193_2_3j10 : SpanFeatureComponent (atomOwner ⟨1193,by decide⟩) 113 (⟨25780337749,45298483200,by decide,by decide⟩ : ℚ) (⟨14919377,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1193_2_3v (by simp) n1193_2_3t10
private theorem n1193_1_1j10 : SpanFeatureComponent (atomOwner ⟨1193,by decide⟩) 113 (⟨3222498871,5662310400,by decide,by decide⟩ : ℚ) (⟨14919377,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1193_2_2j10 n1193_2_3j10
private theorem n1193_0_0j10 : SpanFeatureComponent (atomOwner ⟨1193,by decide⟩) 113 (⟨6293773,11059200,by decide,by decide⟩ : ℚ) (⟨14919377,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1193_1_0j10 n1193_1_1j10
private theorem n1193_0_0j4 : SpanFeatureComponent (atomOwner ⟨1193,by decide⟩) 113 (⟨6293773,11059200,by decide,by decide⟩ : ℚ) (⟨14919377,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1193_valid endpointValue1194_valid endpointPass1193_4
theorem atomReplay1193 : Numerics.SpanFeatureBounds (atomOwner ⟨1193,by decide⟩) (atomSpan ⟨1193,by decide⟩) (atomLeft ⟨1193,by decide⟩) (atomRight ⟨1193,by decide⟩) := by
  have hs : atomSpan ⟨1193,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1193,by decide⟩ = (⟨6293773,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1193,by decide⟩ = (⟨14919377,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1193_0_0j0
  · exact n1193_0_0j1
  · exact n1193_0_0j2
  · exact n1193_0_0j3
  · exact n1193_0_0j4
  · exact n1193_0_0j5
  · exact n1193_0_0j6
  · exact n1193_0_0j7
  · exact n1193_0_0j8
  · exact n1193_0_0j9
  · exact n1193_0_0j10
private theorem n1194_0_0j0 : SpanFeatureComponent (atomOwner ⟨1194,by decide⟩) 113 (⟨14919377,26214400,by decide,by decide⟩ : ℚ) (⟨50355577,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1194_0_0v (by simp) n1194_0_0t0
private theorem n1194_0_0j1 : SpanFeatureComponent (atomOwner ⟨1194,by decide⟩) 113 (⟨14919377,26214400,by decide,by decide⟩ : ℚ) (⟨50355577,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1194_0_0v (by simp) n1194_0_0t1
private theorem n1194_0_0j2 : SpanFeatureComponent (atomOwner ⟨1194,by decide⟩) 113 (⟨14919377,26214400,by decide,by decide⟩ : ℚ) (⟨50355577,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1194_0_0v (by simp) n1194_0_0t2
private theorem n1194_0_0j3 : SpanFeatureComponent (atomOwner ⟨1194,by decide⟩) 113 (⟨14919377,26214400,by decide,by decide⟩ : ℚ) (⟨50355577,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1194_0_0v (by simp) n1194_0_0t3
private theorem n1194_0_0j5 : SpanFeatureComponent (atomOwner ⟨1194,by decide⟩) 113 (⟨14919377,26214400,by decide,by decide⟩ : ℚ) (⟨50355577,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1194_0_0v (by simp) n1194_0_0t5
private theorem n1194_0_0j6 : SpanFeatureComponent (atomOwner ⟨1194,by decide⟩) 113 (⟨14919377,26214400,by decide,by decide⟩ : ℚ) (⟨50355577,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1194_0_0v (fun _ => activeSpan113) n1194_0_0t6
private theorem n1194_0_0j7 : SpanFeatureComponent (atomOwner ⟨1194,by decide⟩) 113 (⟨14919377,26214400,by decide,by decide⟩ : ℚ) (⟨50355577,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1194_0_0v (by simp) n1194_0_0t7
private theorem n1194_0_0j8 : SpanFeatureComponent (atomOwner ⟨1194,by decide⟩) 113 (⟨14919377,26214400,by decide,by decide⟩ : ℚ) (⟨50355577,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1194_0_0v (by simp) n1194_0_0t8
private theorem n1194_0_0j9 : SpanFeatureComponent (atomOwner ⟨1194,by decide⟩) 113 (⟨14919377,26214400,by decide,by decide⟩ : ℚ) (⟨50355577,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1194_0_0v (by simp) n1194_0_0t9
private theorem n1194_2_0j10 : SpanFeatureComponent (atomOwner ⟨1194,by decide⟩) 113 (⟨14919377,26214400,by decide,by decide⟩ : ℚ) (⟨25781028083,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1194_2_0v (by simp) n1194_2_0t10
private theorem n1194_2_1j10 : SpanFeatureComponent (atomOwner ⟨1194,by decide⟩) 113 (⟨25781028083,45298483200,by decide,by decide⟩ : ℚ) (⟨3222671453,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1194_2_1v (by simp) n1194_2_1t10
private theorem n1194_1_0j10 : SpanFeatureComponent (atomOwner ⟨1194,by decide⟩) 113 (⟨14919377,26214400,by decide,by decide⟩ : ℚ) (⟨3222671453,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1194_2_0j10 n1194_2_1j10
private theorem n1194_2_2j10 : SpanFeatureComponent (atomOwner ⟨1194,by decide⟩) 113 (⟨3222671453,5662310400,by decide,by decide⟩ : ℚ) (⟨954878299,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1194_2_2v (by simp) n1194_2_2t10
private theorem n1194_2_3j10 : SpanFeatureComponent (atomOwner ⟨1194,by decide⟩) 113 (⟨954878299,1677721600,by decide,by decide⟩ : ℚ) (⟨50355577,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1194_2_3v (by simp) n1194_2_3t10
private theorem n1194_1_1j10 : SpanFeatureComponent (atomOwner ⟨1194,by decide⟩) 113 (⟨3222671453,5662310400,by decide,by decide⟩ : ℚ) (⟨50355577,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1194_2_2j10 n1194_2_3j10
private theorem n1194_0_0j10 : SpanFeatureComponent (atomOwner ⟨1194,by decide⟩) 113 (⟨14919377,26214400,by decide,by decide⟩ : ℚ) (⟨50355577,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1194_1_0j10 n1194_1_1j10
private theorem n1194_0_0j4 : SpanFeatureComponent (atomOwner ⟨1194,by decide⟩) 113 (⟨14919377,26214400,by decide,by decide⟩ : ℚ) (⟨50355577,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1194_valid endpointValue1195_valid endpointPass1194_4
theorem atomReplay1194 : Numerics.SpanFeatureBounds (atomOwner ⟨1194,by decide⟩) (atomSpan ⟨1194,by decide⟩) (atomLeft ⟨1194,by decide⟩) (atomRight ⟨1194,by decide⟩) := by
  have hs : atomSpan ⟨1194,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1194,by decide⟩ = (⟨14919377,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1194,by decide⟩ = (⟨50355577,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1194_0_0j0
  · exact n1194_0_0j1
  · exact n1194_0_0j2
  · exact n1194_0_0j3
  · exact n1194_0_0j4
  · exact n1194_0_0j5
  · exact n1194_0_0j6
  · exact n1194_0_0j7
  · exact n1194_0_0j8
  · exact n1194_0_0j9
  · exact n1194_0_0j10
private theorem n1195_0_0j0 : SpanFeatureComponent (atomOwner ⟨1195,by decide⟩) 113 (⟨50355577,88473600,by decide,by decide⟩ : ℚ) (⟨402865777,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1195_0_0v (by simp) n1195_0_0t0
private theorem n1195_0_0j1 : SpanFeatureComponent (atomOwner ⟨1195,by decide⟩) 113 (⟨50355577,88473600,by decide,by decide⟩ : ℚ) (⟨402865777,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1195_0_0v (by simp) n1195_0_0t1
private theorem n1195_0_0j2 : SpanFeatureComponent (atomOwner ⟨1195,by decide⟩) 113 (⟨50355577,88473600,by decide,by decide⟩ : ℚ) (⟨402865777,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1195_0_0v (by simp) n1195_0_0t2
private theorem n1195_0_0j3 : SpanFeatureComponent (atomOwner ⟨1195,by decide⟩) 113 (⟨50355577,88473600,by decide,by decide⟩ : ℚ) (⟨402865777,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1195_0_0v (by simp) n1195_0_0t3
private theorem n1195_0_0j5 : SpanFeatureComponent (atomOwner ⟨1195,by decide⟩) 113 (⟨50355577,88473600,by decide,by decide⟩ : ℚ) (⟨402865777,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1195_0_0v (by simp) n1195_0_0t5
private theorem n1195_0_0j6 : SpanFeatureComponent (atomOwner ⟨1195,by decide⟩) 113 (⟨50355577,88473600,by decide,by decide⟩ : ℚ) (⟨402865777,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1195_0_0v (fun _ => activeSpan113) n1195_0_0t6
private theorem n1195_0_0j7 : SpanFeatureComponent (atomOwner ⟨1195,by decide⟩) 113 (⟨50355577,88473600,by decide,by decide⟩ : ℚ) (⟨402865777,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1195_0_0v (by simp) n1195_0_0t7
private theorem n1195_0_0j8 : SpanFeatureComponent (atomOwner ⟨1195,by decide⟩) 113 (⟨50355577,88473600,by decide,by decide⟩ : ℚ) (⟨402865777,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1195_0_0v (by simp) n1195_0_0t8
private theorem n1195_0_0j9 : SpanFeatureComponent (atomOwner ⟨1195,by decide⟩) 113 (⟨50355577,88473600,by decide,by decide⟩ : ℚ) (⟨402865777,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1195_0_0v (by simp) n1195_0_0t9
private theorem n1195_2_0j10 : SpanFeatureComponent (atomOwner ⟨1195,by decide⟩) 113 (⟨50355577,88473600,by decide,by decide⟩ : ℚ) (⟨25782395671,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1195_2_0v (by simp) n1195_2_0t10
private theorem n1195_2_1j10 : SpanFeatureComponent (atomOwner ⟨1195,by decide⟩) 113 (⟨25782395671,45298483200,by decide,by decide⟩ : ℚ) (⟨119364513,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1195_2_1v (by simp) n1195_2_1t10
private theorem n1195_1_0j10 : SpanFeatureComponent (atomOwner ⟨1195,by decide⟩) 113 (⟨50355577,88473600,by decide,by decide⟩ : ℚ) (⟨119364513,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1195_2_0j10 n1195_2_1j10
private theorem n1195_2_2j10 : SpanFeatureComponent (atomOwner ⟨1195,by decide⟩) 113 (⟨119364513,209715200,by decide,by decide⟩ : ℚ) (⟨25783072829,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1195_2_2v (by simp) n1195_2_2t10
private theorem n1195_2_3j10 : SpanFeatureComponent (atomOwner ⟨1195,by decide⟩) 113 (⟨25783072829,45298483200,by decide,by decide⟩ : ℚ) (⟨402865777,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1195_2_3v (by simp) n1195_2_3t10
private theorem n1195_1_1j10 : SpanFeatureComponent (atomOwner ⟨1195,by decide⟩) 113 (⟨119364513,209715200,by decide,by decide⟩ : ℚ) (⟨402865777,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1195_2_2j10 n1195_2_3j10
private theorem n1195_0_0j10 : SpanFeatureComponent (atomOwner ⟨1195,by decide⟩) 113 (⟨50355577,88473600,by decide,by decide⟩ : ℚ) (⟨402865777,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1195_1_0j10 n1195_1_1j10
private theorem n1195_0_0j4 : SpanFeatureComponent (atomOwner ⟨1195,by decide⟩) 113 (⟨50355577,88473600,by decide,by decide⟩ : ℚ) (⟨402865777,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1195_valid endpointValue1196_valid endpointPass1195_4
theorem atomReplay1195 : Numerics.SpanFeatureBounds (atomOwner ⟨1195,by decide⟩) (atomSpan ⟨1195,by decide⟩) (atomLeft ⟨1195,by decide⟩) (atomRight ⟨1195,by decide⟩) := by
  have hs : atomSpan ⟨1195,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1195,by decide⟩ = (⟨50355577,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1195,by decide⟩ = (⟨402865777,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1195_0_0j0
  · exact n1195_0_0j1
  · exact n1195_0_0j2
  · exact n1195_0_0j3
  · exact n1195_0_0j4
  · exact n1195_0_0j5
  · exact n1195_0_0j6
  · exact n1195_0_0j7
  · exact n1195_0_0j8
  · exact n1195_0_0j9
  · exact n1195_0_0j10
private theorem n1196_0_0j0 : SpanFeatureComponent (atomOwner ⟨1196,by decide⟩) 113 (⟨402865777,707788800,by decide,by decide⟩ : ℚ) (⟨3643,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1196_0_0v (by simp) n1196_0_0t0
private theorem n1196_0_0j1 : SpanFeatureComponent (atomOwner ⟨1196,by decide⟩) 113 (⟨402865777,707788800,by decide,by decide⟩ : ℚ) (⟨3643,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1196_0_0v (by simp) n1196_0_0t1
private theorem n1196_0_0j2 : SpanFeatureComponent (atomOwner ⟨1196,by decide⟩) 113 (⟨402865777,707788800,by decide,by decide⟩ : ℚ) (⟨3643,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1196_0_0v (by simp) n1196_0_0t2
private theorem n1196_0_0j3 : SpanFeatureComponent (atomOwner ⟨1196,by decide⟩) 113 (⟨402865777,707788800,by decide,by decide⟩ : ℚ) (⟨3643,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1196_0_0v (by simp) n1196_0_0t3
private theorem n1196_0_0j5 : SpanFeatureComponent (atomOwner ⟨1196,by decide⟩) 113 (⟨402865777,707788800,by decide,by decide⟩ : ℚ) (⟨3643,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1196_0_0v (by simp) n1196_0_0t5
private theorem n1196_0_0j6 : SpanFeatureComponent (atomOwner ⟨1196,by decide⟩) 113 (⟨402865777,707788800,by decide,by decide⟩ : ℚ) (⟨3643,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1196_0_0v (fun _ => activeSpan113) n1196_0_0t6
private theorem n1196_0_0j7 : SpanFeatureComponent (atomOwner ⟨1196,by decide⟩) 113 (⟨402865777,707788800,by decide,by decide⟩ : ℚ) (⟨3643,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1196_0_0v (by simp) n1196_0_0t7
private theorem n1196_0_0j8 : SpanFeatureComponent (atomOwner ⟨1196,by decide⟩) 113 (⟨402865777,707788800,by decide,by decide⟩ : ℚ) (⟨3643,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1196_0_0v (by simp) n1196_0_0t8
private theorem n1196_0_0j9 : SpanFeatureComponent (atomOwner ⟨1196,by decide⟩) 113 (⟨402865777,707788800,by decide,by decide⟩ : ℚ) (⟨3643,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1196_0_0v (by simp) n1196_0_0t9
private theorem n1196_2_0j10 : SpanFeatureComponent (atomOwner ⟨1196,by decide⟩) 113 (⟨402865777,707788800,by decide,by decide⟩ : ℚ) (⟨954953537,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1196_2_0v (by simp) n1196_2_0t10
private theorem n1196_2_1j10 : SpanFeatureComponent (atomOwner ⟨1196,by decide⟩) 113 (⟨954953537,1677721600,by decide,by decide⟩ : ℚ) (⟨3223010017,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1196_2_1v (by simp) n1196_2_1t10
private theorem n1196_1_0j10 : SpanFeatureComponent (atomOwner ⟨1196,by decide⟩) 113 (⟨402865777,707788800,by decide,by decide⟩ : ℚ) (⟨3223010017,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1196_2_0j10 n1196_2_1j10
private theorem n1196_2_2j10 : SpanFeatureComponent (atomOwner ⟨1196,by decide⟩) 113 (⟨3223010017,5662310400,by decide,by decide⟩ : ℚ) (⟨25784413633,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1196_2_2v (by simp) n1196_2_2t10
private theorem n1196_2_3j10 : SpanFeatureComponent (atomOwner ⟨1196,by decide⟩) 113 (⟨25784413633,45298483200,by decide,by decide⟩ : ℚ) (⟨3643,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1196_2_3v (by simp) n1196_2_3t10
private theorem n1196_1_1j10 : SpanFeatureComponent (atomOwner ⟨1196,by decide⟩) 113 (⟨3223010017,5662310400,by decide,by decide⟩ : ℚ) (⟨3643,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1196_2_2j10 n1196_2_3j10
private theorem n1196_0_0j10 : SpanFeatureComponent (atomOwner ⟨1196,by decide⟩) 113 (⟨402865777,707788800,by decide,by decide⟩ : ℚ) (⟨3643,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1196_1_0j10 n1196_1_1j10
private theorem n1196_0_0j4 : SpanFeatureComponent (atomOwner ⟨1196,by decide⟩) 113 (⟨402865777,707788800,by decide,by decide⟩ : ℚ) (⟨3643,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1196_valid endpointValue1197_valid endpointPass1196_4
theorem atomReplay1196 : Numerics.SpanFeatureBounds (atomOwner ⟨1196,by decide⟩) (atomSpan ⟨1196,by decide⟩) (atomLeft ⟨1196,by decide⟩) (atomRight ⟨1196,by decide⟩) := by
  have hs : atomSpan ⟨1196,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1196,by decide⟩ = (⟨402865777,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1196,by decide⟩ = (⟨3643,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1196_0_0j0
  · exact n1196_0_0j1
  · exact n1196_0_0j2
  · exact n1196_0_0j3
  · exact n1196_0_0j4
  · exact n1196_0_0j5
  · exact n1196_0_0j6
  · exact n1196_0_0j7
  · exact n1196_0_0j8
  · exact n1196_0_0j9
  · exact n1196_0_0j10
private theorem n1197_0_0j0 : SpanFeatureComponent (atomOwner ⟨1197,by decide⟩) 113 (⟨3643,6400,by decide,by decide⟩ : ℚ) (⟨402907247,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1197_0_0v (by simp) n1197_0_0t0
private theorem n1197_0_0j1 : SpanFeatureComponent (atomOwner ⟨1197,by decide⟩) 113 (⟨3643,6400,by decide,by decide⟩ : ℚ) (⟨402907247,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1197_0_0v (by simp) n1197_0_0t1
private theorem n1197_0_0j2 : SpanFeatureComponent (atomOwner ⟨1197,by decide⟩) 113 (⟨3643,6400,by decide,by decide⟩ : ℚ) (⟨402907247,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1197_0_0v (by simp) n1197_0_0t2
private theorem n1197_0_0j3 : SpanFeatureComponent (atomOwner ⟨1197,by decide⟩) 113 (⟨3643,6400,by decide,by decide⟩ : ℚ) (⟨402907247,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1197_0_0v (by simp) n1197_0_0t3
private theorem n1197_0_0j5 : SpanFeatureComponent (atomOwner ⟨1197,by decide⟩) 113 (⟨3643,6400,by decide,by decide⟩ : ℚ) (⟨402907247,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1197_0_0v (by simp) n1197_0_0t5
private theorem n1197_0_0j6 : SpanFeatureComponent (atomOwner ⟨1197,by decide⟩) 113 (⟨3643,6400,by decide,by decide⟩ : ℚ) (⟨402907247,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1197_0_0v (fun _ => activeSpan113) n1197_0_0t6
private theorem n1197_0_0j7 : SpanFeatureComponent (atomOwner ⟨1197,by decide⟩) 113 (⟨3643,6400,by decide,by decide⟩ : ℚ) (⟨402907247,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1197_0_0v (by simp) n1197_0_0t7
private theorem n1197_0_0j8 : SpanFeatureComponent (atomOwner ⟨1197,by decide⟩) 113 (⟨3643,6400,by decide,by decide⟩ : ℚ) (⟨402907247,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1197_0_0v (by simp) n1197_0_0t8
private theorem n1197_0_0j9 : SpanFeatureComponent (atomOwner ⟨1197,by decide⟩) 113 (⟨3643,6400,by decide,by decide⟩ : ℚ) (⟨402907247,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1197_0_0v (by simp) n1197_0_0t9
private theorem n1197_2_0j10 : SpanFeatureComponent (atomOwner ⟨1197,by decide⟩) 113 (⟨3643,6400,by decide,by decide⟩ : ℚ) (⟨25785077183,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1197_2_0v (by simp) n1197_2_0t10
private theorem n1197_2_1j10 : SpanFeatureComponent (atomOwner ⟨1197,by decide⟩) 113 (⟨25785077183,45298483200,by decide,by decide⟩ : ℚ) (⟨3223175903,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1197_2_1v (by simp) n1197_2_1t10
private theorem n1197_1_0j10 : SpanFeatureComponent (atomOwner ⟨1197,by decide⟩) 113 (⟨3643,6400,by decide,by decide⟩ : ℚ) (⟨3223175903,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1197_2_0j10 n1197_2_1j10
private theorem n1197_2_2j10 : SpanFeatureComponent (atomOwner ⟨1197,by decide⟩) 113 (⟨3223175903,5662310400,by decide,by decide⟩ : ℚ) (⟨955027263,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1197_2_2v (by simp) n1197_2_2t10
private theorem n1197_2_3j10 : SpanFeatureComponent (atomOwner ⟨1197,by decide⟩) 113 (⟨955027263,1677721600,by decide,by decide⟩ : ℚ) (⟨402907247,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1197_2_3v (by simp) n1197_2_3t10
private theorem n1197_1_1j10 : SpanFeatureComponent (atomOwner ⟨1197,by decide⟩) 113 (⟨3223175903,5662310400,by decide,by decide⟩ : ℚ) (⟨402907247,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1197_2_2j10 n1197_2_3j10
private theorem n1197_0_0j10 : SpanFeatureComponent (atomOwner ⟨1197,by decide⟩) 113 (⟨3643,6400,by decide,by decide⟩ : ℚ) (⟨402907247,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1197_1_0j10 n1197_1_1j10
private theorem n1197_0_0j4 : SpanFeatureComponent (atomOwner ⟨1197,by decide⟩) 113 (⟨3643,6400,by decide,by decide⟩ : ℚ) (⟨402907247,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1197_valid endpointValue1198_valid endpointPass1197_4
theorem atomReplay1197 : Numerics.SpanFeatureBounds (atomOwner ⟨1197,by decide⟩) (atomSpan ⟨1197,by decide⟩) (atomLeft ⟨1197,by decide⟩) (atomRight ⟨1197,by decide⟩) := by
  have hs : atomSpan ⟨1197,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1197,by decide⟩ = (⟨3643,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1197,by decide⟩ = (⟨402907247,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1197_0_0j0
  · exact n1197_0_0j1
  · exact n1197_0_0j2
  · exact n1197_0_0j3
  · exact n1197_0_0j4
  · exact n1197_0_0j5
  · exact n1197_0_0j6
  · exact n1197_0_0j7
  · exact n1197_0_0j8
  · exact n1197_0_0j9
  · exact n1197_0_0j10
private theorem n1198_0_0j0 : SpanFeatureComponent (atomOwner ⟨1198,by decide⟩) 113 (⟨402907247,707788800,by decide,by decide⟩ : ℚ) (⟨50365943,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1198_0_0v (by simp) n1198_0_0t0
private theorem n1198_0_0j1 : SpanFeatureComponent (atomOwner ⟨1198,by decide⟩) 113 (⟨402907247,707788800,by decide,by decide⟩ : ℚ) (⟨50365943,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1198_0_0v (by simp) n1198_0_0t1
private theorem n1198_0_0j2 : SpanFeatureComponent (atomOwner ⟨1198,by decide⟩) 113 (⟨402907247,707788800,by decide,by decide⟩ : ℚ) (⟨50365943,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1198_0_0v (by simp) n1198_0_0t2
private theorem n1198_0_0j3 : SpanFeatureComponent (atomOwner ⟨1198,by decide⟩) 113 (⟨402907247,707788800,by decide,by decide⟩ : ℚ) (⟨50365943,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1198_0_0v (by simp) n1198_0_0t3
private theorem n1198_0_0j5 : SpanFeatureComponent (atomOwner ⟨1198,by decide⟩) 113 (⟨402907247,707788800,by decide,by decide⟩ : ℚ) (⟨50365943,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1198_0_0v (by simp) n1198_0_0t5
private theorem n1198_0_0j6 : SpanFeatureComponent (atomOwner ⟨1198,by decide⟩) 113 (⟨402907247,707788800,by decide,by decide⟩ : ℚ) (⟨50365943,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1198_0_0v (fun _ => activeSpan113) n1198_0_0t6
private theorem n1198_0_0j7 : SpanFeatureComponent (atomOwner ⟨1198,by decide⟩) 113 (⟨402907247,707788800,by decide,by decide⟩ : ℚ) (⟨50365943,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1198_0_0v (by simp) n1198_0_0t7
private theorem n1198_0_0j8 : SpanFeatureComponent (atomOwner ⟨1198,by decide⟩) 113 (⟨402907247,707788800,by decide,by decide⟩ : ℚ) (⟨50365943,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1198_0_0v (by simp) n1198_0_0t8
private theorem n1198_0_0j9 : SpanFeatureComponent (atomOwner ⟨1198,by decide⟩) 113 (⟨402907247,707788800,by decide,by decide⟩ : ℚ) (⟨50365943,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1198_0_0v (by simp) n1198_0_0t9
private theorem n1198_2_0j10 : SpanFeatureComponent (atomOwner ⟨1198,by decide⟩) 113 (⟨402907247,707788800,by decide,by decide⟩ : ℚ) (⟨25786390339,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1198_2_0v (by simp) n1198_2_0t10
private theorem n1198_2_1j10 : SpanFeatureComponent (atomOwner ⟨1198,by decide⟩) 113 (⟨25786390339,45298483200,by decide,by decide⟩ : ℚ) (⟨119382943,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1198_2_1v (by simp) n1198_2_1t10
private theorem n1198_1_0j10 : SpanFeatureComponent (atomOwner ⟨1198,by decide⟩) 113 (⟨402907247,707788800,by decide,by decide⟩ : ℚ) (⟨119382943,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1198_2_0j10 n1198_2_1j10
private theorem n1198_2_2j10 : SpanFeatureComponent (atomOwner ⟨1198,by decide⟩) 113 (⟨119382943,209715200,by decide,by decide⟩ : ℚ) (⟨25787039849,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1198_2_2v (by simp) n1198_2_2t10
private theorem n1198_2_3j10 : SpanFeatureComponent (atomOwner ⟨1198,by decide⟩) 113 (⟨25787039849,45298483200,by decide,by decide⟩ : ℚ) (⟨50365943,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1198_2_3v (by simp) n1198_2_3t10
private theorem n1198_1_1j10 : SpanFeatureComponent (atomOwner ⟨1198,by decide⟩) 113 (⟨119382943,209715200,by decide,by decide⟩ : ℚ) (⟨50365943,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1198_2_2j10 n1198_2_3j10
private theorem n1198_0_0j10 : SpanFeatureComponent (atomOwner ⟨1198,by decide⟩) 113 (⟨402907247,707788800,by decide,by decide⟩ : ℚ) (⟨50365943,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1198_1_0j10 n1198_1_1j10
private theorem n1198_0_0j4 : SpanFeatureComponent (atomOwner ⟨1198,by decide⟩) 113 (⟨402907247,707788800,by decide,by decide⟩ : ℚ) (⟨50365943,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1198_valid endpointValue1199_valid endpointPass1198_4
theorem atomReplay1198 : Numerics.SpanFeatureBounds (atomOwner ⟨1198,by decide⟩) (atomSpan ⟨1198,by decide⟩) (atomLeft ⟨1198,by decide⟩) (atomRight ⟨1198,by decide⟩) := by
  have hs : atomSpan ⟨1198,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1198,by decide⟩ = (⟨402907247,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1198,by decide⟩ = (⟨50365943,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1198_0_0j0
  · exact n1198_0_0j1
  · exact n1198_0_0j2
  · exact n1198_0_0j3
  · exact n1198_0_0j4
  · exact n1198_0_0j5
  · exact n1198_0_0j6
  · exact n1198_0_0j7
  · exact n1198_0_0j8
  · exact n1198_0_0j9
  · exact n1198_0_0j10
private theorem n1199_0_0j0 : SpanFeatureComponent (atomOwner ⟨1199,by decide⟩) 113 (⟨50365943,88473600,by decide,by decide⟩ : ℚ) (⟨14923983,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1199_0_0v (by simp) n1199_0_0t0
private theorem n1199_0_0j1 : SpanFeatureComponent (atomOwner ⟨1199,by decide⟩) 113 (⟨50365943,88473600,by decide,by decide⟩ : ℚ) (⟨14923983,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1199_0_0v (by simp) n1199_0_0t1
private theorem n1199_0_0j2 : SpanFeatureComponent (atomOwner ⟨1199,by decide⟩) 113 (⟨50365943,88473600,by decide,by decide⟩ : ℚ) (⟨14923983,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1199_0_0v (by simp) n1199_0_0t2
private theorem n1199_0_0j3 : SpanFeatureComponent (atomOwner ⟨1199,by decide⟩) 113 (⟨50365943,88473600,by decide,by decide⟩ : ℚ) (⟨14923983,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1199_0_0v (by simp) n1199_0_0t3
private theorem n1199_0_0j5 : SpanFeatureComponent (atomOwner ⟨1199,by decide⟩) 113 (⟨50365943,88473600,by decide,by decide⟩ : ℚ) (⟨14923983,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1199_0_0v (by simp) n1199_0_0t5
private theorem n1199_0_0j6 : SpanFeatureComponent (atomOwner ⟨1199,by decide⟩) 113 (⟨50365943,88473600,by decide,by decide⟩ : ℚ) (⟨14923983,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1199_0_0v (fun _ => activeSpan113) n1199_0_0t6
private theorem n1199_0_0j7 : SpanFeatureComponent (atomOwner ⟨1199,by decide⟩) 113 (⟨50365943,88473600,by decide,by decide⟩ : ℚ) (⟨14923983,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1199_0_0v (by simp) n1199_0_0t7
private theorem n1199_0_0j8 : SpanFeatureComponent (atomOwner ⟨1199,by decide⟩) 113 (⟨50365943,88473600,by decide,by decide⟩ : ℚ) (⟨14923983,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1199_0_0v (by simp) n1199_0_0t8
private theorem n1199_0_0j9 : SpanFeatureComponent (atomOwner ⟨1199,by decide⟩) 113 (⟨50365943,88473600,by decide,by decide⟩ : ℚ) (⟨14923983,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1199_0_0v (by simp) n1199_0_0t9
private theorem n1199_2_0j10 : SpanFeatureComponent (atomOwner ⟨1199,by decide⟩) 113 (⟨50365943,88473600,by decide,by decide⟩ : ℚ) (⟨955099429,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1199_2_0v (by simp) n1199_2_0t10
private theorem n1199_2_1j10 : SpanFeatureComponent (atomOwner ⟨1199,by decide⟩) 113 (⟨955099429,1677721600,by decide,by decide⟩ : ℚ) (⟨3223500643,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1199_2_1v (by simp) n1199_2_1t10
private theorem n1199_1_0j10 : SpanFeatureComponent (atomOwner ⟨1199,by decide⟩) 113 (⟨50365943,88473600,by decide,by decide⟩ : ℚ) (⟨3223500643,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1199_2_0j10 n1199_2_1j10
private theorem n1199_2_2j10 : SpanFeatureComponent (atomOwner ⟨1199,by decide⟩) 113 (⟨3223500643,5662310400,by decide,by decide⟩ : ℚ) (⟨25788324493,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1199_2_2v (by simp) n1199_2_2t10
private theorem n1199_2_3j10 : SpanFeatureComponent (atomOwner ⟨1199,by decide⟩) 113 (⟨25788324493,45298483200,by decide,by decide⟩ : ℚ) (⟨14923983,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1199_2_3v (by simp) n1199_2_3t10
private theorem n1199_1_1j10 : SpanFeatureComponent (atomOwner ⟨1199,by decide⟩) 113 (⟨3223500643,5662310400,by decide,by decide⟩ : ℚ) (⟨14923983,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1199_2_2j10 n1199_2_3j10
private theorem n1199_0_0j10 : SpanFeatureComponent (atomOwner ⟨1199,by decide⟩) 113 (⟨50365943,88473600,by decide,by decide⟩ : ℚ) (⟨14923983,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1199_1_0j10 n1199_1_1j10
private theorem n1199_0_0j4 : SpanFeatureComponent (atomOwner ⟨1199,by decide⟩) 113 (⟨50365943,88473600,by decide,by decide⟩ : ℚ) (⟨14923983,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1199_valid endpointValue1200_valid endpointPass1199_4
theorem atomReplay1199 : Numerics.SpanFeatureBounds (atomOwner ⟨1199,by decide⟩) (atomSpan ⟨1199,by decide⟩) (atomLeft ⟨1199,by decide⟩) (atomRight ⟨1199,by decide⟩) := by
  have hs : atomSpan ⟨1199,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1199,by decide⟩ = (⟨50365943,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1199,by decide⟩ = (⟨14923983,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1199_0_0j0
  · exact n1199_0_0j1
  · exact n1199_0_0j2
  · exact n1199_0_0j3
  · exact n1199_0_0j4
  · exact n1199_0_0j5
  · exact n1199_0_0j6
  · exact n1199_0_0j7
  · exact n1199_0_0j8
  · exact n1199_0_0j9
  · exact n1199_0_0j10
private theorem n1200_0_0j0 : SpanFeatureComponent (atomOwner ⟨1200,by decide⟩) 113 (⟨14923983,26214400,by decide,by decide⟩ : ℚ) (⟨6296363,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1200_0_0v (by simp) n1200_0_0t0
private theorem n1200_0_0j1 : SpanFeatureComponent (atomOwner ⟨1200,by decide⟩) 113 (⟨14923983,26214400,by decide,by decide⟩ : ℚ) (⟨6296363,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1200_0_0v (by simp) n1200_0_0t1
private theorem n1200_0_0j2 : SpanFeatureComponent (atomOwner ⟨1200,by decide⟩) 113 (⟨14923983,26214400,by decide,by decide⟩ : ℚ) (⟨6296363,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1200_0_0v (by simp) n1200_0_0t2
private theorem n1200_0_0j3 : SpanFeatureComponent (atomOwner ⟨1200,by decide⟩) 113 (⟨14923983,26214400,by decide,by decide⟩ : ℚ) (⟨6296363,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1200_0_0v (by simp) n1200_0_0t3
private theorem n1200_0_0j5 : SpanFeatureComponent (atomOwner ⟨1200,by decide⟩) 113 (⟨14923983,26214400,by decide,by decide⟩ : ℚ) (⟨6296363,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1200_0_0v (by simp) n1200_0_0t5
private theorem n1200_0_0j6 : SpanFeatureComponent (atomOwner ⟨1200,by decide⟩) 113 (⟨14923983,26214400,by decide,by decide⟩ : ℚ) (⟨6296363,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1200_0_0v (fun _ => activeSpan113) n1200_0_0t6
private theorem n1200_0_0j7 : SpanFeatureComponent (atomOwner ⟨1200,by decide⟩) 113 (⟨14923983,26214400,by decide,by decide⟩ : ℚ) (⟨6296363,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1200_0_0v (by simp) n1200_0_0t7
private theorem n1200_0_0j8 : SpanFeatureComponent (atomOwner ⟨1200,by decide⟩) 113 (⟨14923983,26214400,by decide,by decide⟩ : ℚ) (⟨6296363,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1200_0_0v (by simp) n1200_0_0t8
private theorem n1200_0_0j9 : SpanFeatureComponent (atomOwner ⟨1200,by decide⟩) 113 (⟨14923983,26214400,by decide,by decide⟩ : ℚ) (⟨6296363,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1200_0_0v (by simp) n1200_0_0t9
private theorem n1200_2_0j10 : SpanFeatureComponent (atomOwner ⟨1200,by decide⟩) 113 (⟨14923983,26214400,by decide,by decide⟩ : ℚ) (⟨25788959531,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1200_2_0v (by simp) n1200_2_0t10
private theorem n1200_2_1j10 : SpanFeatureComponent (atomOwner ⟨1200,by decide⟩) 113 (⟨25788959531,45298483200,by decide,by decide⟩ : ℚ) (⟨3223659401,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1200_2_1v (by simp) n1200_2_1t10
private theorem n1200_1_0j10 : SpanFeatureComponent (atomOwner ⟨1200,by decide⟩) 113 (⟨14923983,26214400,by decide,by decide⟩ : ℚ) (⟨3223659401,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1200_2_0j10 n1200_2_1j10
private theorem n1200_2_2j10 : SpanFeatureComponent (atomOwner ⟨1200,by decide⟩) 113 (⟨3223659401,5662310400,by decide,by decide⟩ : ℚ) (⟨955169987,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1200_2_2v (by simp) n1200_2_2t10
private theorem n1200_2_3j10 : SpanFeatureComponent (atomOwner ⟨1200,by decide⟩) 113 (⟨955169987,1677721600,by decide,by decide⟩ : ℚ) (⟨6296363,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1200_2_3v (by simp) n1200_2_3t10
private theorem n1200_1_1j10 : SpanFeatureComponent (atomOwner ⟨1200,by decide⟩) 113 (⟨3223659401,5662310400,by decide,by decide⟩ : ℚ) (⟨6296363,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1200_2_2j10 n1200_2_3j10
private theorem n1200_0_0j10 : SpanFeatureComponent (atomOwner ⟨1200,by decide⟩) 113 (⟨14923983,26214400,by decide,by decide⟩ : ℚ) (⟨6296363,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1200_1_0j10 n1200_1_1j10
private theorem n1200_0_0j4 : SpanFeatureComponent (atomOwner ⟨1200,by decide⟩) 113 (⟨14923983,26214400,by decide,by decide⟩ : ℚ) (⟨6296363,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1200_valid endpointValue1201_valid endpointPass1200_4
theorem atomReplay1200 : Numerics.SpanFeatureBounds (atomOwner ⟨1200,by decide⟩) (atomSpan ⟨1200,by decide⟩) (atomLeft ⟨1200,by decide⟩) (atomRight ⟨1200,by decide⟩) := by
  have hs : atomSpan ⟨1200,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1200,by decide⟩ = (⟨14923983,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1200,by decide⟩ = (⟨6296363,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1200_0_0j0
  · exact n1200_0_0j1
  · exact n1200_0_0j2
  · exact n1200_0_0j3
  · exact n1200_0_0j4
  · exact n1200_0_0j5
  · exact n1200_0_0j6
  · exact n1200_0_0j7
  · exact n1200_0_0j8
  · exact n1200_0_0j9
  · exact n1200_0_0j10
private theorem n1201_0_0j0 : SpanFeatureComponent (atomOwner ⟨1201,by decide⟩) 113 (⟨6296363,11059200,by decide,by decide⟩ : ℚ) (⟨402986611,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1201_0_0v (by simp) n1201_0_0t0
private theorem n1201_0_0j1 : SpanFeatureComponent (atomOwner ⟨1201,by decide⟩) 113 (⟨6296363,11059200,by decide,by decide⟩ : ℚ) (⟨402986611,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1201_0_0v (by simp) n1201_0_0t1
private theorem n1201_0_0j2 : SpanFeatureComponent (atomOwner ⟨1201,by decide⟩) 113 (⟨6296363,11059200,by decide,by decide⟩ : ℚ) (⟨402986611,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1201_0_0v (by simp) n1201_0_0t2
private theorem n1201_0_0j3 : SpanFeatureComponent (atomOwner ⟨1201,by decide⟩) 113 (⟨6296363,11059200,by decide,by decide⟩ : ℚ) (⟨402986611,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1201_0_0v (by simp) n1201_0_0t3
private theorem n1201_0_0j5 : SpanFeatureComponent (atomOwner ⟨1201,by decide⟩) 113 (⟨6296363,11059200,by decide,by decide⟩ : ℚ) (⟨402986611,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1201_0_0v (by simp) n1201_0_0t5
private theorem n1201_0_0j6 : SpanFeatureComponent (atomOwner ⟨1201,by decide⟩) 113 (⟨6296363,11059200,by decide,by decide⟩ : ℚ) (⟨402986611,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1201_0_0v (fun _ => activeSpan113) n1201_0_0t6
private theorem n1201_0_0j7 : SpanFeatureComponent (atomOwner ⟨1201,by decide⟩) 113 (⟨6296363,11059200,by decide,by decide⟩ : ℚ) (⟨402986611,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1201_0_0v (by simp) n1201_0_0t7
private theorem n1201_0_0j8 : SpanFeatureComponent (atomOwner ⟨1201,by decide⟩) 113 (⟨6296363,11059200,by decide,by decide⟩ : ℚ) (⟨402986611,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1201_0_0v (by simp) n1201_0_0t8
private theorem n1201_0_0j9 : SpanFeatureComponent (atomOwner ⟨1201,by decide⟩) 113 (⟨6296363,11059200,by decide,by decide⟩ : ℚ) (⟨402986611,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1201_0_0v (by simp) n1201_0_0t9
private theorem n1201_2_0j10 : SpanFeatureComponent (atomOwner ⟨1201,by decide⟩) 113 (⟨6296363,11059200,by decide,by decide⟩ : ℚ) (⟨25790214799,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1201_2_0v (by simp) n1201_2_0t10
private theorem n1201_2_1j10 : SpanFeatureComponent (atomOwner ⟨1201,by decide⟩) 113 (⟨25790214799,45298483200,by decide,by decide⟩ : ℚ) (⟨119400581,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1201_2_1v (by simp) n1201_2_1t10
private theorem n1201_1_0j10 : SpanFeatureComponent (atomOwner ⟨1201,by decide⟩) 113 (⟨6296363,11059200,by decide,by decide⟩ : ℚ) (⟨119400581,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1201_2_0j10 n1201_2_1j10
private theorem n1201_2_2j10 : SpanFeatureComponent (atomOwner ⟨1201,by decide⟩) 113 (⟨119400581,209715200,by decide,by decide⟩ : ℚ) (⟨25790834933,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1201_2_2v (by simp) n1201_2_2t10
private theorem n1201_2_3j10 : SpanFeatureComponent (atomOwner ⟨1201,by decide⟩) 113 (⟨25790834933,45298483200,by decide,by decide⟩ : ℚ) (⟨402986611,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1201_2_3v (by simp) n1201_2_3t10
private theorem n1201_1_1j10 : SpanFeatureComponent (atomOwner ⟨1201,by decide⟩) 113 (⟨119400581,209715200,by decide,by decide⟩ : ℚ) (⟨402986611,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1201_2_2j10 n1201_2_3j10
private theorem n1201_0_0j10 : SpanFeatureComponent (atomOwner ⟨1201,by decide⟩) 113 (⟨6296363,11059200,by decide,by decide⟩ : ℚ) (⟨402986611,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1201_1_0j10 n1201_1_1j10
private theorem n1201_0_0j4 : SpanFeatureComponent (atomOwner ⟨1201,by decide⟩) 113 (⟨6296363,11059200,by decide,by decide⟩ : ℚ) (⟨402986611,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1201_valid endpointValue1202_valid endpointPass1201_4
theorem atomReplay1201 : Numerics.SpanFeatureBounds (atomOwner ⟨1201,by decide⟩) (atomSpan ⟨1201,by decide⟩) (atomLeft ⟨1201,by decide⟩) (atomRight ⟨1201,by decide⟩) := by
  have hs : atomSpan ⟨1201,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1201,by decide⟩ = (⟨6296363,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1201,by decide⟩ = (⟨402986611,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1201_0_0j0
  · exact n1201_0_0j1
  · exact n1201_0_0j2
  · exact n1201_0_0j3
  · exact n1201_0_0j4
  · exact n1201_0_0j5
  · exact n1201_0_0j6
  · exact n1201_0_0j7
  · exact n1201_0_0j8
  · exact n1201_0_0j9
  · exact n1201_0_0j10
private theorem n1202_0_0j0 : SpanFeatureComponent (atomOwner ⟨1202,by decide⟩) 113 (⟨402986611,707788800,by decide,by decide⟩ : ℚ) (⟨1865767,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1202_0_0v (by simp) n1202_0_0t0
private theorem n1202_0_0j1 : SpanFeatureComponent (atomOwner ⟨1202,by decide⟩) 113 (⟨402986611,707788800,by decide,by decide⟩ : ℚ) (⟨1865767,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1202_0_0v (by simp) n1202_0_0t1
private theorem n1202_0_0j2 : SpanFeatureComponent (atomOwner ⟨1202,by decide⟩) 113 (⟨402986611,707788800,by decide,by decide⟩ : ℚ) (⟨1865767,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1202_0_0v (by simp) n1202_0_0t2
private theorem n1202_0_0j3 : SpanFeatureComponent (atomOwner ⟨1202,by decide⟩) 113 (⟨402986611,707788800,by decide,by decide⟩ : ℚ) (⟨1865767,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1202_0_0v (by simp) n1202_0_0t3
private theorem n1202_0_0j5 : SpanFeatureComponent (atomOwner ⟨1202,by decide⟩) 113 (⟨402986611,707788800,by decide,by decide⟩ : ℚ) (⟨1865767,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1202_0_0v (by simp) n1202_0_0t5
private theorem n1202_0_0j6 : SpanFeatureComponent (atomOwner ⟨1202,by decide⟩) 113 (⟨402986611,707788800,by decide,by decide⟩ : ℚ) (⟨1865767,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1202_0_0v (fun _ => activeSpan113) n1202_0_0t6
private theorem n1202_0_0j7 : SpanFeatureComponent (atomOwner ⟨1202,by decide⟩) 113 (⟨402986611,707788800,by decide,by decide⟩ : ℚ) (⟨1865767,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1202_0_0v (by simp) n1202_0_0t7
private theorem n1202_0_0j8 : SpanFeatureComponent (atomOwner ⟨1202,by decide⟩) 113 (⟨402986611,707788800,by decide,by decide⟩ : ℚ) (⟨1865767,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1202_0_0v (by simp) n1202_0_0t8
private theorem n1202_0_0j9 : SpanFeatureComponent (atomOwner ⟨1202,by decide⟩) 113 (⟨402986611,707788800,by decide,by decide⟩ : ℚ) (⟨1865767,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1202_0_0v (by simp) n1202_0_0t9
private theorem n1202_2_0j10 : SpanFeatureComponent (atomOwner ⟨1202,by decide⟩) 113 (⟨402986611,707788800,by decide,by decide⟩ : ℚ) (⟨955238889,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1202_2_0v (by simp) n1202_2_0t10
private theorem n1202_2_1j10 : SpanFeatureComponent (atomOwner ⟨1202,by decide⟩) 113 (⟨955238889,1677721600,by decide,by decide⟩ : ℚ) (⟨3223969453,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1202_2_1v (by simp) n1202_2_1t10
private theorem n1202_1_0j10 : SpanFeatureComponent (atomOwner ⟨1202,by decide⟩) 113 (⟨402986611,707788800,by decide,by decide⟩ : ℚ) (⟨3223969453,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1202_2_0j10 n1202_2_1j10
private theorem n1202_2_2j10 : SpanFeatureComponent (atomOwner ⟨1202,by decide⟩) 113 (⟨3223969453,5662310400,by decide,by decide⟩ : ℚ) (⟨25792059961,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1202_2_2v (by simp) n1202_2_2t10
private theorem n1202_2_3j10 : SpanFeatureComponent (atomOwner ⟨1202,by decide⟩) 113 (⟨25792059961,45298483200,by decide,by decide⟩ : ℚ) (⟨1865767,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1202_2_3v (by simp) n1202_2_3t10
private theorem n1202_1_1j10 : SpanFeatureComponent (atomOwner ⟨1202,by decide⟩) 113 (⟨3223969453,5662310400,by decide,by decide⟩ : ℚ) (⟨1865767,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1202_2_2j10 n1202_2_3j10
private theorem n1202_0_0j10 : SpanFeatureComponent (atomOwner ⟨1202,by decide⟩) 113 (⟨402986611,707788800,by decide,by decide⟩ : ℚ) (⟨1865767,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1202_1_0j10 n1202_1_1j10
private theorem n1202_0_0j4 : SpanFeatureComponent (atomOwner ⟨1202,by decide⟩) 113 (⟨402986611,707788800,by decide,by decide⟩ : ℚ) (⟨1865767,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1202_valid endpointValue1203_valid endpointPass1202_4
theorem atomReplay1202 : Numerics.SpanFeatureBounds (atomOwner ⟨1202,by decide⟩) (atomSpan ⟨1202,by decide⟩) (atomLeft ⟨1202,by decide⟩) (atomRight ⟨1202,by decide⟩) := by
  have hs : atomSpan ⟨1202,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1202,by decide⟩ = (⟨402986611,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1202,by decide⟩ = (⟨1865767,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1202_0_0j0
  · exact n1202_0_0j1
  · exact n1202_0_0j2
  · exact n1202_0_0j3
  · exact n1202_0_0j4
  · exact n1202_0_0j5
  · exact n1202_0_0j6
  · exact n1202_0_0j7
  · exact n1202_0_0j8
  · exact n1202_0_0j9
  · exact n1202_0_0j10
private theorem n1203_0_0j0 : SpanFeatureComponent (atomOwner ⟨1203,by decide⟩) 113 (⟨1865767,3276800,by decide,by decide⟩ : ℚ) (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1203_0_0v (by simp) n1203_0_0t0
private theorem n1203_0_0j1 : SpanFeatureComponent (atomOwner ⟨1203,by decide⟩) 113 (⟨1865767,3276800,by decide,by decide⟩ : ℚ) (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1203_0_0v (by simp) n1203_0_0t1
private theorem n1203_0_0j2 : SpanFeatureComponent (atomOwner ⟨1203,by decide⟩) 113 (⟨1865767,3276800,by decide,by decide⟩ : ℚ) (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1203_0_0v (by simp) n1203_0_0t2
private theorem n1203_0_0j3 : SpanFeatureComponent (atomOwner ⟨1203,by decide⟩) 113 (⟨1865767,3276800,by decide,by decide⟩ : ℚ) (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1203_0_0v (by simp) n1203_0_0t3
private theorem n1203_0_0j5 : SpanFeatureComponent (atomOwner ⟨1203,by decide⟩) 113 (⟨1865767,3276800,by decide,by decide⟩ : ℚ) (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1203_0_0v (by simp) n1203_0_0t5
private theorem n1203_0_0j6 : SpanFeatureComponent (atomOwner ⟨1203,by decide⟩) 113 (⟨1865767,3276800,by decide,by decide⟩ : ℚ) (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1203_0_0v (fun _ => activeSpan113) n1203_0_0t6
private theorem n1203_0_0j7 : SpanFeatureComponent (atomOwner ⟨1203,by decide⟩) 113 (⟨1865767,3276800,by decide,by decide⟩ : ℚ) (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1203_0_0v (by simp) n1203_0_0t7
private theorem n1203_0_0j8 : SpanFeatureComponent (atomOwner ⟨1203,by decide⟩) 113 (⟨1865767,3276800,by decide,by decide⟩ : ℚ) (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1203_0_0v (by simp) n1203_0_0t8
private theorem n1203_0_0j9 : SpanFeatureComponent (atomOwner ⟨1203,by decide⟩) 113 (⟨1865767,3276800,by decide,by decide⟩ : ℚ) (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1203_0_0v (by simp) n1203_0_0t9
private theorem n1203_1_0j10 : SpanFeatureComponent (atomOwner ⟨1203,by decide⟩) 113 (⟨1865767,3276800,by decide,by decide⟩ : ℚ) (⟨25792664759,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1203_1_0v (by simp) n1203_1_0t10
private theorem n1203_1_1j10 : SpanFeatureComponent (atomOwner ⟨1203,by decide⟩) 113 (⟨25792664759,45298483200,by decide,by decide⟩ : ℚ) (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1203_1_1v (by simp) n1203_1_1t10
private theorem n1203_0_0j10 : SpanFeatureComponent (atomOwner ⟨1203,by decide⟩) 113 (⟨1865767,3276800,by decide,by decide⟩ : ℚ) (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1203_1_0j10 n1203_1_1j10
private theorem n1203_0_0j4 : SpanFeatureComponent (atomOwner ⟨1203,by decide⟩) 113 (⟨1865767,3276800,by decide,by decide⟩ : ℚ) (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1203_valid endpointValue1204_valid endpointPass1203_4
theorem atomReplay1203 : Numerics.SpanFeatureBounds (atomOwner ⟨1203,by decide⟩) (atomSpan ⟨1203,by decide⟩) (atomLeft ⟨1203,by decide⟩) (atomRight ⟨1203,by decide⟩) := by
  have hs : atomSpan ⟨1203,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1203,by decide⟩ = (⟨1865767,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1203,by decide⟩ = (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1203_0_0j0
  · exact n1203_0_0j1
  · exact n1203_0_0j2
  · exact n1203_0_0j3
  · exact n1203_0_0j4
  · exact n1203_0_0j5
  · exact n1203_0_0j6
  · exact n1203_0_0j7
  · exact n1203_0_0j8
  · exact n1203_0_0j9
  · exact n1203_0_0j10
private theorem n1204_0_0j0 : SpanFeatureComponent (atomOwner ⟨1204,by decide⟩) 113 (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) (⟨403024409,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1204_0_0v (by simp) n1204_0_0t0
private theorem n1204_0_0j1 : SpanFeatureComponent (atomOwner ⟨1204,by decide⟩) 113 (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) (⟨403024409,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1204_0_0v (by simp) n1204_0_0t1
private theorem n1204_0_0j2 : SpanFeatureComponent (atomOwner ⟨1204,by decide⟩) 113 (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) (⟨403024409,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1204_0_0v (by simp) n1204_0_0t2
private theorem n1204_0_0j3 : SpanFeatureComponent (atomOwner ⟨1204,by decide⟩) 113 (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) (⟨403024409,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1204_0_0v (by simp) n1204_0_0t3
private theorem n1204_0_0j5 : SpanFeatureComponent (atomOwner ⟨1204,by decide⟩) 113 (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) (⟨403024409,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1204_0_0v (by simp) n1204_0_0t5
private theorem n1204_0_0j6 : SpanFeatureComponent (atomOwner ⟨1204,by decide⟩) 113 (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) (⟨403024409,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1204_0_0v (fun _ => activeSpan113) n1204_0_0t6
private theorem n1204_0_0j7 : SpanFeatureComponent (atomOwner ⟨1204,by decide⟩) 113 (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) (⟨403024409,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1204_0_0v (by simp) n1204_0_0t7
private theorem n1204_0_0j8 : SpanFeatureComponent (atomOwner ⟨1204,by decide⟩) 113 (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) (⟨403024409,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1204_0_0v (by simp) n1204_0_0t8
private theorem n1204_0_0j9 : SpanFeatureComponent (atomOwner ⟨1204,by decide⟩) 113 (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) (⟨403024409,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1204_0_0v (by simp) n1204_0_0t9
private theorem n1204_1_0j10 : SpanFeatureComponent (atomOwner ⟨1204,by decide⟩) 113 (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) (⟨955306087,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1204_1_0v (by simp) n1204_1_0t10
private theorem n1204_1_1j10 : SpanFeatureComponent (atomOwner ⟨1204,by decide⟩) 113 (⟨955306087,1677721600,by decide,by decide⟩ : ℚ) (⟨403024409,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1204_1_1v (by simp) n1204_1_1t10
private theorem n1204_0_0j10 : SpanFeatureComponent (atomOwner ⟨1204,by decide⟩) 113 (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) (⟨403024409,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1204_1_0j10 n1204_1_1j10
private theorem n1204_0_0j4 : SpanFeatureComponent (atomOwner ⟨1204,by decide⟩) 113 (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) (⟨403024409,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1204_valid endpointValue1205_valid endpointPass1204_4
theorem atomReplay1204 : Numerics.SpanFeatureBounds (atomOwner ⟨1204,by decide⟩) (atomSpan ⟨1204,by decide⟩) (atomLeft ⟨1204,by decide⟩) (atomRight ⟨1204,by decide⟩) := by
  have hs : atomSpan ⟨1204,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1204,by decide⟩ = (⟨3224120651,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1204,by decide⟩ = (⟨403024409,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1204_0_0j0
  · exact n1204_0_0j1
  · exact n1204_0_0j2
  · exact n1204_0_0j3
  · exact n1204_0_0j4
  · exact n1204_0_0j5
  · exact n1204_0_0j6
  · exact n1204_0_0j7
  · exact n1204_0_0j8
  · exact n1204_0_0j9
  · exact n1204_0_0j10
private theorem n1205_0_0j0 : SpanFeatureComponent (atomOwner ⟨1205,by decide⟩) 113 (⟨403024409,707788800,by decide,by decide⟩ : ℚ) (⟨119417379,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1205_0_0v (by simp) n1205_0_0t0
private theorem n1205_0_0j1 : SpanFeatureComponent (atomOwner ⟨1205,by decide⟩) 113 (⟨403024409,707788800,by decide,by decide⟩ : ℚ) (⟨119417379,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1205_0_0v (by simp) n1205_0_0t1
private theorem n1205_0_0j2 : SpanFeatureComponent (atomOwner ⟨1205,by decide⟩) 113 (⟨403024409,707788800,by decide,by decide⟩ : ℚ) (⟨119417379,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1205_0_0v (by simp) n1205_0_0t2
private theorem n1205_0_0j3 : SpanFeatureComponent (atomOwner ⟨1205,by decide⟩) 113 (⟨403024409,707788800,by decide,by decide⟩ : ℚ) (⟨119417379,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1205_0_0v (by simp) n1205_0_0t3
private theorem n1205_0_0j5 : SpanFeatureComponent (atomOwner ⟨1205,by decide⟩) 113 (⟨403024409,707788800,by decide,by decide⟩ : ℚ) (⟨119417379,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1205_0_0v (by simp) n1205_0_0t5
private theorem n1205_0_0j6 : SpanFeatureComponent (atomOwner ⟨1205,by decide⟩) 113 (⟨403024409,707788800,by decide,by decide⟩ : ℚ) (⟨119417379,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1205_0_0v (fun _ => activeSpan113) n1205_0_0t6
private theorem n1205_0_0j7 : SpanFeatureComponent (atomOwner ⟨1205,by decide⟩) 113 (⟨403024409,707788800,by decide,by decide⟩ : ℚ) (⟨119417379,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1205_0_0v (by simp) n1205_0_0t7
private theorem n1205_0_0j8 : SpanFeatureComponent (atomOwner ⟨1205,by decide⟩) 113 (⟨403024409,707788800,by decide,by decide⟩ : ℚ) (⟨119417379,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1205_0_0v (by simp) n1205_0_0t8
private theorem n1205_0_0j9 : SpanFeatureComponent (atomOwner ⟨1205,by decide⟩) 113 (⟨403024409,707788800,by decide,by decide⟩ : ℚ) (⟨119417379,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1205_0_0v (by simp) n1205_0_0t9
private theorem n1205_1_0j10 : SpanFeatureComponent (atomOwner ⟨1205,by decide⟩) 113 (⟨403024409,707788800,by decide,by decide⟩ : ℚ) (⟨25793858683,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1205_1_0v (by simp) n1205_1_0t10
private theorem n1205_1_1j10 : SpanFeatureComponent (atomOwner ⟨1205,by decide⟩) 113 (⟨25793858683,45298483200,by decide,by decide⟩ : ℚ) (⟨119417379,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1205_1_1v (by simp) n1205_1_1t10
private theorem n1205_0_0j10 : SpanFeatureComponent (atomOwner ⟨1205,by decide⟩) 113 (⟨403024409,707788800,by decide,by decide⟩ : ℚ) (⟨119417379,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1205_1_0j10 n1205_1_1j10
private theorem n1205_0_0j4 : SpanFeatureComponent (atomOwner ⟨1205,by decide⟩) 113 (⟨403024409,707788800,by decide,by decide⟩ : ℚ) (⟨119417379,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1205_valid endpointValue1206_valid endpointPass1205_4
theorem atomReplay1205 : Numerics.SpanFeatureBounds (atomOwner ⟨1205,by decide⟩) (atomSpan ⟨1205,by decide⟩) (atomLeft ⟨1205,by decide⟩) (atomRight ⟨1205,by decide⟩) := by
  have hs : atomSpan ⟨1205,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1205,by decide⟩ = (⟨403024409,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1205,by decide⟩ = (⟨119417379,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1205_0_0j0
  · exact n1205_0_0j1
  · exact n1205_0_0j2
  · exact n1205_0_0j3
  · exact n1205_0_0j4
  · exact n1205_0_0j5
  · exact n1205_0_0j6
  · exact n1205_0_0j7
  · exact n1205_0_0j8
  · exact n1205_0_0j9
  · exact n1205_0_0j10
private theorem n1206_0_0j0 : SpanFeatureComponent (atomOwner ⟨1206,by decide⟩) 113 (⟨119417379,209715200,by decide,by decide⟩ : ℚ) (⟨787193,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1206_0_0v (by simp) n1206_0_0t0
private theorem n1206_0_0j1 : SpanFeatureComponent (atomOwner ⟨1206,by decide⟩) 113 (⟨119417379,209715200,by decide,by decide⟩ : ℚ) (⟨787193,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1206_0_0v (by simp) n1206_0_0t1
private theorem n1206_0_0j2 : SpanFeatureComponent (atomOwner ⟨1206,by decide⟩) 113 (⟨119417379,209715200,by decide,by decide⟩ : ℚ) (⟨787193,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1206_0_0v (by simp) n1206_0_0t2
private theorem n1206_0_0j3 : SpanFeatureComponent (atomOwner ⟨1206,by decide⟩) 113 (⟨119417379,209715200,by decide,by decide⟩ : ℚ) (⟨787193,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1206_0_0v (by simp) n1206_0_0t3
private theorem n1206_0_0j5 : SpanFeatureComponent (atomOwner ⟨1206,by decide⟩) 113 (⟨119417379,209715200,by decide,by decide⟩ : ℚ) (⟨787193,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1206_0_0v (by simp) n1206_0_0t5
private theorem n1206_0_0j6 : SpanFeatureComponent (atomOwner ⟨1206,by decide⟩) 113 (⟨119417379,209715200,by decide,by decide⟩ : ℚ) (⟨787193,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1206_0_0v (fun _ => activeSpan113) n1206_0_0t6
private theorem n1206_0_0j7 : SpanFeatureComponent (atomOwner ⟨1206,by decide⟩) 113 (⟨119417379,209715200,by decide,by decide⟩ : ℚ) (⟨787193,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1206_0_0v (by simp) n1206_0_0t7
private theorem n1206_0_0j8 : SpanFeatureComponent (atomOwner ⟨1206,by decide⟩) 113 (⟨119417379,209715200,by decide,by decide⟩ : ℚ) (⟨787193,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1206_0_0v (by simp) n1206_0_0t8
private theorem n1206_0_0j9 : SpanFeatureComponent (atomOwner ⟨1206,by decide⟩) 113 (⟨119417379,209715200,by decide,by decide⟩ : ℚ) (⟨787193,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1206_0_0v (by simp) n1206_0_0t9
private theorem n1206_1_0j10 : SpanFeatureComponent (atomOwner ⟨1206,by decide⟩) 113 (⟨119417379,209715200,by decide,by decide⟩ : ℚ) (⟨25794447713,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1206_1_0v (by simp) n1206_1_0t10
private theorem n1206_1_1j10 : SpanFeatureComponent (atomOwner ⟨1206,by decide⟩) 113 (⟨25794447713,45298483200,by decide,by decide⟩ : ℚ) (⟨787193,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1206_1_1v (by simp) n1206_1_1t10
private theorem n1206_0_0j10 : SpanFeatureComponent (atomOwner ⟨1206,by decide⟩) 113 (⟨119417379,209715200,by decide,by decide⟩ : ℚ) (⟨787193,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1206_1_0j10 n1206_1_1j10
private theorem n1206_0_0j4 : SpanFeatureComponent (atomOwner ⟨1206,by decide⟩) 113 (⟨119417379,209715200,by decide,by decide⟩ : ℚ) (⟨787193,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1206_valid endpointValue1207_valid endpointPass1206_4
theorem atomReplay1206 : Numerics.SpanFeatureBounds (atomOwner ⟨1206,by decide⟩) (atomSpan ⟨1206,by decide⟩) (atomLeft ⟨1206,by decide⟩) (atomRight ⟨1206,by decide⟩) := by
  have hs : atomSpan ⟨1206,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1206,by decide⟩ = (⟨119417379,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1206,by decide⟩ = (⟨787193,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1206_0_0j0
  · exact n1206_0_0j1
  · exact n1206_0_0j2
  · exact n1206_0_0j3
  · exact n1206_0_0j4
  · exact n1206_0_0j5
  · exact n1206_0_0j6
  · exact n1206_0_0j7
  · exact n1206_0_0j8
  · exact n1206_0_0j9
  · exact n1206_0_0j10
private theorem n1207_0_0j0 : SpanFeatureComponent (atomOwner ⟨1207,by decide⟩) 113 (⟨787193,1382400,by decide,by decide⟩ : ℚ) (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1207_0_0v (by simp) n1207_0_0t0
private theorem n1207_0_0j1 : SpanFeatureComponent (atomOwner ⟨1207,by decide⟩) 113 (⟨787193,1382400,by decide,by decide⟩ : ℚ) (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1207_0_0v (by simp) n1207_0_0t1
private theorem n1207_0_0j2 : SpanFeatureComponent (atomOwner ⟨1207,by decide⟩) 113 (⟨787193,1382400,by decide,by decide⟩ : ℚ) (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1207_0_0v (by simp) n1207_0_0t2
private theorem n1207_0_0j3 : SpanFeatureComponent (atomOwner ⟨1207,by decide⟩) 113 (⟨787193,1382400,by decide,by decide⟩ : ℚ) (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1207_0_0v (by simp) n1207_0_0t3
private theorem n1207_0_0j5 : SpanFeatureComponent (atomOwner ⟨1207,by decide⟩) 113 (⟨787193,1382400,by decide,by decide⟩ : ℚ) (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1207_0_0v (by simp) n1207_0_0t5
private theorem n1207_0_0j6 : SpanFeatureComponent (atomOwner ⟨1207,by decide⟩) 113 (⟨787193,1382400,by decide,by decide⟩ : ℚ) (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1207_0_0v (fun _ => activeSpan113) n1207_0_0t6
private theorem n1207_0_0j7 : SpanFeatureComponent (atomOwner ⟨1207,by decide⟩) 113 (⟨787193,1382400,by decide,by decide⟩ : ℚ) (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1207_0_0v (by simp) n1207_0_0t7
private theorem n1207_0_0j8 : SpanFeatureComponent (atomOwner ⟨1207,by decide⟩) 113 (⟨787193,1382400,by decide,by decide⟩ : ℚ) (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1207_0_0v (by simp) n1207_0_0t8
private theorem n1207_0_0j9 : SpanFeatureComponent (atomOwner ⟨1207,by decide⟩) 113 (⟨787193,1382400,by decide,by decide⟩ : ℚ) (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1207_0_0v (by simp) n1207_0_0t9
private theorem n1207_1_0j10 : SpanFeatureComponent (atomOwner ⟨1207,by decide⟩) 113 (⟨787193,1382400,by decide,by decide⟩ : ℚ) (⟨955371533,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1207_1_0v (by simp) n1207_1_0t10
private theorem n1207_1_1j10 : SpanFeatureComponent (atomOwner ⟨1207,by decide⟩) 113 (⟨955371533,1677721600,by decide,by decide⟩ : ℚ) (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1207_1_1v (by simp) n1207_1_1t10
private theorem n1207_0_0j10 : SpanFeatureComponent (atomOwner ⟨1207,by decide⟩) 113 (⟨787193,1382400,by decide,by decide⟩ : ℚ) (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1207_1_0j10 n1207_1_1j10
private theorem n1207_0_0j4 : SpanFeatureComponent (atomOwner ⟨1207,by decide⟩) 113 (⟨787193,1382400,by decide,by decide⟩ : ℚ) (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1207_valid endpointValue1208_valid endpointPass1207_4
theorem atomReplay1207 : Numerics.SpanFeatureBounds (atomOwner ⟨1207,by decide⟩) (atomSpan ⟨1207,by decide⟩) (atomLeft ⟨1207,by decide⟩) (atomRight ⟨1207,by decide⟩) := by
  have hs : atomSpan ⟨1207,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1207,by decide⟩ = (⟨787193,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1207,by decide⟩ = (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1207_0_0j0
  · exact n1207_0_0j1
  · exact n1207_0_0j2
  · exact n1207_0_0j3
  · exact n1207_0_0j4
  · exact n1207_0_0j5
  · exact n1207_0_0j6
  · exact n1207_0_0j7
  · exact n1207_0_0j8
  · exact n1207_0_0j9
  · exact n1207_0_0j10
private theorem n1208_0_0j0 : SpanFeatureComponent (atomOwner ⟨1208,by decide⟩) 113 (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) (⟨14928181,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1208_0_0v (by simp) n1208_0_0t0
private theorem n1208_0_0j1 : SpanFeatureComponent (atomOwner ⟨1208,by decide⟩) 113 (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) (⟨14928181,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1208_0_0v (by simp) n1208_0_0t1
private theorem n1208_0_0j2 : SpanFeatureComponent (atomOwner ⟨1208,by decide⟩) 113 (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) (⟨14928181,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1208_0_0v (by simp) n1208_0_0t2
private theorem n1208_0_0j3 : SpanFeatureComponent (atomOwner ⟨1208,by decide⟩) 113 (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) (⟨14928181,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1208_0_0v (by simp) n1208_0_0t3
private theorem n1208_0_0j5 : SpanFeatureComponent (atomOwner ⟨1208,by decide⟩) 113 (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) (⟨14928181,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1208_0_0v (by simp) n1208_0_0t5
private theorem n1208_0_0j6 : SpanFeatureComponent (atomOwner ⟨1208,by decide⟩) 113 (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) (⟨14928181,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1208_0_0v (fun _ => activeSpan113) n1208_0_0t6
private theorem n1208_0_0j7 : SpanFeatureComponent (atomOwner ⟨1208,by decide⟩) 113 (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) (⟨14928181,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1208_0_0v (by simp) n1208_0_0t7
private theorem n1208_0_0j8 : SpanFeatureComponent (atomOwner ⟨1208,by decide⟩) 113 (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) (⟨14928181,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1208_0_0v (by simp) n1208_0_0t8
private theorem n1208_0_0j9 : SpanFeatureComponent (atomOwner ⟨1208,by decide⟩) 113 (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) (⟨14928181,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1208_0_0v (by simp) n1208_0_0t9
private theorem n1208_1_0j10 : SpanFeatureComponent (atomOwner ⟨1208,by decide⟩) 113 (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) (⟨25795609669,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1208_1_0v (by simp) n1208_1_0t10
private theorem n1208_1_1j10 : SpanFeatureComponent (atomOwner ⟨1208,by decide⟩) 113 (⟨25795609669,45298483200,by decide,by decide⟩ : ℚ) (⟨14928181,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1208_1_1v (by simp) n1208_1_1t10
private theorem n1208_0_0j10 : SpanFeatureComponent (atomOwner ⟨1208,by decide⟩) 113 (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) (⟨14928181,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1208_1_0j10 n1208_1_1j10
private theorem n1208_0_0j4 : SpanFeatureComponent (atomOwner ⟨1208,by decide⟩) 113 (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) (⟨14928181,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1208_valid endpointValue1209_valid endpointPass1208_4
theorem atomReplay1208 : Numerics.SpanFeatureBounds (atomOwner ⟨1208,by decide⟩) (atomSpan ⟨1208,by decide⟩) (atomLeft ⟨1208,by decide⟩) (atomRight ⟨1208,by decide⟩) := by
  have hs : atomSpan ⟨1208,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1208,by decide⟩ = (⟨3224415151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1208,by decide⟩ = (⟨14928181,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1208_0_0j0
  · exact n1208_0_0j1
  · exact n1208_0_0j2
  · exact n1208_0_0j3
  · exact n1208_0_0j4
  · exact n1208_0_0j5
  · exact n1208_0_0j6
  · exact n1208_0_0j7
  · exact n1208_0_0j8
  · exact n1208_0_0j9
  · exact n1208_0_0j10
private theorem n1209_0_0j0 : SpanFeatureComponent (atomOwner ⟨1209,by decide⟩) 113 (⟨14928181,26214400,by decide,by decide⟩ : ℚ) (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1209_0_0v (by simp) n1209_0_0t0
private theorem n1209_0_0j1 : SpanFeatureComponent (atomOwner ⟨1209,by decide⟩) 113 (⟨14928181,26214400,by decide,by decide⟩ : ℚ) (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1209_0_0v (by simp) n1209_0_0t1
private theorem n1209_0_0j2 : SpanFeatureComponent (atomOwner ⟨1209,by decide⟩) 113 (⟨14928181,26214400,by decide,by decide⟩ : ℚ) (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1209_0_0v (by simp) n1209_0_0t2
private theorem n1209_0_0j3 : SpanFeatureComponent (atomOwner ⟨1209,by decide⟩) 113 (⟨14928181,26214400,by decide,by decide⟩ : ℚ) (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1209_0_0v (by simp) n1209_0_0t3
private theorem n1209_0_0j5 : SpanFeatureComponent (atomOwner ⟨1209,by decide⟩) 113 (⟨14928181,26214400,by decide,by decide⟩ : ℚ) (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1209_0_0v (by simp) n1209_0_0t5
private theorem n1209_0_0j6 : SpanFeatureComponent (atomOwner ⟨1209,by decide⟩) 113 (⟨14928181,26214400,by decide,by decide⟩ : ℚ) (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1209_0_0v (fun _ => activeSpan113) n1209_0_0t6
private theorem n1209_0_0j7 : SpanFeatureComponent (atomOwner ⟨1209,by decide⟩) 113 (⟨14928181,26214400,by decide,by decide⟩ : ℚ) (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1209_0_0v (by simp) n1209_0_0t7
private theorem n1209_0_0j8 : SpanFeatureComponent (atomOwner ⟨1209,by decide⟩) 113 (⟨14928181,26214400,by decide,by decide⟩ : ℚ) (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1209_0_0v (by simp) n1209_0_0t8
private theorem n1209_0_0j9 : SpanFeatureComponent (atomOwner ⟨1209,by decide⟩) 113 (⟨14928181,26214400,by decide,by decide⟩ : ℚ) (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1209_0_0v (by simp) n1209_0_0t9
private theorem n1209_1_0j10 : SpanFeatureComponent (atomOwner ⟨1209,by decide⟩) 113 (⟨14928181,26214400,by decide,by decide⟩ : ℚ) (⟨25796182499,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1209_1_0v (by simp) n1209_1_0t10
private theorem n1209_1_1j10 : SpanFeatureComponent (atomOwner ⟨1209,by decide⟩) 113 (⟨25796182499,45298483200,by decide,by decide⟩ : ℚ) (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1209_1_1v (by simp) n1209_1_1t10
private theorem n1209_0_0j10 : SpanFeatureComponent (atomOwner ⟨1209,by decide⟩) 113 (⟨14928181,26214400,by decide,by decide⟩ : ℚ) (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1209_1_0j10 n1209_1_1j10
private theorem n1209_0_0j4 : SpanFeatureComponent (atomOwner ⟨1209,by decide⟩) 113 (⟨14928181,26214400,by decide,by decide⟩ : ℚ) (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1209_valid endpointValue1210_valid endpointPass1209_4
theorem atomReplay1209 : Numerics.SpanFeatureBounds (atomOwner ⟨1209,by decide⟩) (atomSpan ⟨1209,by decide⟩) (atomLeft ⟨1209,by decide⟩) (atomRight ⟨1209,by decide⟩) := by
  have hs : atomSpan ⟨1209,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1209,by decide⟩ = (⟨14928181,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1209,by decide⟩ = (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1209_0_0j0
  · exact n1209_0_0j1
  · exact n1209_0_0j2
  · exact n1209_0_0j3
  · exact n1209_0_0j4
  · exact n1209_0_0j5
  · exact n1209_0_0j6
  · exact n1209_0_0j7
  · exact n1209_0_0j8
  · exact n1209_0_0j9
  · exact n1209_0_0j10
private theorem n1210_0_0j0 : SpanFeatureComponent (atomOwner ⟨1210,by decide⟩) 113 (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) (⟨50384827,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1210_0_0v (by simp) n1210_0_0t0
private theorem n1210_0_0j1 : SpanFeatureComponent (atomOwner ⟨1210,by decide⟩) 113 (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) (⟨50384827,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1210_0_0v (by simp) n1210_0_0t1
private theorem n1210_0_0j2 : SpanFeatureComponent (atomOwner ⟨1210,by decide⟩) 113 (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) (⟨50384827,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1210_0_0v (by simp) n1210_0_0t2
private theorem n1210_0_0j3 : SpanFeatureComponent (atomOwner ⟨1210,by decide⟩) 113 (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) (⟨50384827,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1210_0_0v (by simp) n1210_0_0t3
private theorem n1210_0_0j5 : SpanFeatureComponent (atomOwner ⟨1210,by decide⟩) 113 (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) (⟨50384827,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1210_0_0v (by simp) n1210_0_0t5
private theorem n1210_0_0j6 : SpanFeatureComponent (atomOwner ⟨1210,by decide⟩) 113 (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) (⟨50384827,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1210_0_0v (fun _ => activeSpan113) n1210_0_0t6
private theorem n1210_0_0j7 : SpanFeatureComponent (atomOwner ⟨1210,by decide⟩) 113 (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) (⟨50384827,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1210_0_0v (by simp) n1210_0_0t7
private theorem n1210_0_0j8 : SpanFeatureComponent (atomOwner ⟨1210,by decide⟩) 113 (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) (⟨50384827,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1210_0_0v (by simp) n1210_0_0t8
private theorem n1210_0_0j9 : SpanFeatureComponent (atomOwner ⟨1210,by decide⟩) 113 (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) (⟨50384827,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1210_0_0v (by simp) n1210_0_0t9
private theorem n1210_1_0j10 : SpanFeatureComponent (atomOwner ⟨1210,by decide⟩) 113 (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) (⟨955435179,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1210_1_0v (by simp) n1210_1_0t10
private theorem n1210_1_1j10 : SpanFeatureComponent (atomOwner ⟨1210,by decide⟩) 113 (⟨955435179,1677721600,by decide,by decide⟩ : ℚ) (⟨50384827,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1210_1_1v (by simp) n1210_1_1t10
private theorem n1210_0_0j10 : SpanFeatureComponent (atomOwner ⟨1210,by decide⟩) 113 (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) (⟨50384827,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1210_1_0j10 n1210_1_1j10
private theorem n1210_0_0j4 : SpanFeatureComponent (atomOwner ⟨1210,by decide⟩) 113 (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) (⟨50384827,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1210_valid endpointValue1211_valid endpointPass1210_4
theorem atomReplay1210 : Numerics.SpanFeatureBounds (atomOwner ⟨1210,by decide⟩) (atomSpan ⟨1210,by decide⟩) (atomLeft ⟨1210,by decide⟩) (atomRight ⟨1210,by decide⟩) := by
  have hs : atomSpan ⟨1210,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1210,by decide⟩ = (⟨3224558357,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1210,by decide⟩ = (⟨50384827,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1210_0_0j0
  · exact n1210_0_0j1
  · exact n1210_0_0j2
  · exact n1210_0_0j3
  · exact n1210_0_0j4
  · exact n1210_0_0j5
  · exact n1210_0_0j6
  · exact n1210_0_0j7
  · exact n1210_0_0j8
  · exact n1210_0_0j9
  · exact n1210_0_0j10
private theorem n1211_0_0j0 : SpanFeatureComponent (atomOwner ⟨1211,by decide⟩) 113 (⟨50384827,88473600,by decide,by decide⟩ : ℚ) (⟨119433289,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1211_0_0v (by simp) n1211_0_0t0
private theorem n1211_0_0j1 : SpanFeatureComponent (atomOwner ⟨1211,by decide⟩) 113 (⟨50384827,88473600,by decide,by decide⟩ : ℚ) (⟨119433289,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1211_0_0v (by simp) n1211_0_0t1
private theorem n1211_0_0j2 : SpanFeatureComponent (atomOwner ⟨1211,by decide⟩) 113 (⟨50384827,88473600,by decide,by decide⟩ : ℚ) (⟨119433289,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1211_0_0v (by simp) n1211_0_0t2
private theorem n1211_0_0j3 : SpanFeatureComponent (atomOwner ⟨1211,by decide⟩) 113 (⟨50384827,88473600,by decide,by decide⟩ : ℚ) (⟨119433289,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1211_0_0v (by simp) n1211_0_0t3
private theorem n1211_0_0j5 : SpanFeatureComponent (atomOwner ⟨1211,by decide⟩) 113 (⟨50384827,88473600,by decide,by decide⟩ : ℚ) (⟨119433289,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1211_0_0v (by simp) n1211_0_0t5
private theorem n1211_0_0j6 : SpanFeatureComponent (atomOwner ⟨1211,by decide⟩) 113 (⟨50384827,88473600,by decide,by decide⟩ : ℚ) (⟨119433289,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1211_0_0v (fun _ => activeSpan113) n1211_0_0t6
private theorem n1211_0_0j7 : SpanFeatureComponent (atomOwner ⟨1211,by decide⟩) 113 (⟨50384827,88473600,by decide,by decide⟩ : ℚ) (⟨119433289,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1211_0_0v (by simp) n1211_0_0t7
private theorem n1211_0_0j8 : SpanFeatureComponent (atomOwner ⟨1211,by decide⟩) 113 (⟨50384827,88473600,by decide,by decide⟩ : ℚ) (⟨119433289,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1211_0_0v (by simp) n1211_0_0t8
private theorem n1211_0_0j9 : SpanFeatureComponent (atomOwner ⟨1211,by decide⟩) 113 (⟨50384827,88473600,by decide,by decide⟩ : ℚ) (⟨119433289,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1211_0_0v (by simp) n1211_0_0t9
private theorem n1211_1_0j10 : SpanFeatureComponent (atomOwner ⟨1211,by decide⟩) 113 (⟨50384827,88473600,by decide,by decide⟩ : ℚ) (⟨25797311623,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1211_1_0v (by simp) n1211_1_0t10
private theorem n1211_1_1j10 : SpanFeatureComponent (atomOwner ⟨1211,by decide⟩) 113 (⟨25797311623,45298483200,by decide,by decide⟩ : ℚ) (⟨119433289,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1211_1_1v (by simp) n1211_1_1t10
private theorem n1211_0_0j10 : SpanFeatureComponent (atomOwner ⟨1211,by decide⟩) 113 (⟨50384827,88473600,by decide,by decide⟩ : ℚ) (⟨119433289,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1211_1_0j10 n1211_1_1j10
private theorem n1211_0_0j4 : SpanFeatureComponent (atomOwner ⟨1211,by decide⟩) 113 (⟨50384827,88473600,by decide,by decide⟩ : ℚ) (⟨119433289,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1211_valid endpointValue1212_valid endpointPass1211_4
theorem atomReplay1211 : Numerics.SpanFeatureBounds (atomOwner ⟨1211,by decide⟩) (atomSpan ⟨1211,by decide⟩) (atomLeft ⟨1211,by decide⟩) (atomRight ⟨1211,by decide⟩) := by
  have hs : atomSpan ⟨1211,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1211,by decide⟩ = (⟨50384827,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1211,by decide⟩ = (⟨119433289,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1211_0_0j0
  · exact n1211_0_0j1
  · exact n1211_0_0j2
  · exact n1211_0_0j3
  · exact n1211_0_0j4
  · exact n1211_0_0j5
  · exact n1211_0_0j6
  · exact n1211_0_0j7
  · exact n1211_0_0j8
  · exact n1211_0_0j9
  · exact n1211_0_0j10
private theorem n1212_0_0j0 : SpanFeatureComponent (atomOwner ⟨1212,by decide⟩) 113 (⟨119433289,209715200,by decide,by decide⟩ : ℚ) (⟨403095997,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1212_0_0v (by simp) n1212_0_0t0
private theorem n1212_0_0j1 : SpanFeatureComponent (atomOwner ⟨1212,by decide⟩) 113 (⟨119433289,209715200,by decide,by decide⟩ : ℚ) (⟨403095997,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1212_0_0v (by simp) n1212_0_0t1
private theorem n1212_0_0j2 : SpanFeatureComponent (atomOwner ⟨1212,by decide⟩) 113 (⟨119433289,209715200,by decide,by decide⟩ : ℚ) (⟨403095997,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1212_0_0v (by simp) n1212_0_0t2
private theorem n1212_0_0j3 : SpanFeatureComponent (atomOwner ⟨1212,by decide⟩) 113 (⟨119433289,209715200,by decide,by decide⟩ : ℚ) (⟨403095997,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1212_0_0v (by simp) n1212_0_0t3
private theorem n1212_0_0j5 : SpanFeatureComponent (atomOwner ⟨1212,by decide⟩) 113 (⟨119433289,209715200,by decide,by decide⟩ : ℚ) (⟨403095997,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1212_0_0v (by simp) n1212_0_0t5
private theorem n1212_0_0j6 : SpanFeatureComponent (atomOwner ⟨1212,by decide⟩) 113 (⟨119433289,209715200,by decide,by decide⟩ : ℚ) (⟨403095997,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1212_0_0v (fun _ => activeSpan113) n1212_0_0t6
private theorem n1212_0_0j7 : SpanFeatureComponent (atomOwner ⟨1212,by decide⟩) 113 (⟨119433289,209715200,by decide,by decide⟩ : ℚ) (⟨403095997,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1212_0_0v (by simp) n1212_0_0t7
private theorem n1212_0_0j8 : SpanFeatureComponent (atomOwner ⟨1212,by decide⟩) 113 (⟨119433289,209715200,by decide,by decide⟩ : ℚ) (⟨403095997,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1212_0_0v (by simp) n1212_0_0t8
private theorem n1212_0_0j9 : SpanFeatureComponent (atomOwner ⟨1212,by decide⟩) 113 (⟨119433289,209715200,by decide,by decide⟩ : ℚ) (⟨403095997,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1212_0_0v (by simp) n1212_0_0t9
private theorem n1212_1_0j10 : SpanFeatureComponent (atomOwner ⟨1212,by decide⟩) 113 (⟨119433289,209715200,by decide,by decide⟩ : ℚ) (⟨25797867821,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1212_1_0v (by simp) n1212_1_0t10
private theorem n1212_1_1j10 : SpanFeatureComponent (atomOwner ⟨1212,by decide⟩) 113 (⟨25797867821,45298483200,by decide,by decide⟩ : ℚ) (⟨403095997,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1212_1_1v (by simp) n1212_1_1t10
private theorem n1212_0_0j10 : SpanFeatureComponent (atomOwner ⟨1212,by decide⟩) 113 (⟨119433289,209715200,by decide,by decide⟩ : ℚ) (⟨403095997,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1212_1_0j10 n1212_1_1j10
private theorem n1212_0_0j4 : SpanFeatureComponent (atomOwner ⟨1212,by decide⟩) 113 (⟨119433289,209715200,by decide,by decide⟩ : ℚ) (⟨403095997,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1212_valid endpointValue1213_valid endpointPass1212_4
theorem atomReplay1212 : Numerics.SpanFeatureBounds (atomOwner ⟨1212,by decide⟩) (atomSpan ⟨1212,by decide⟩) (atomLeft ⟨1212,by decide⟩) (atomRight ⟨1212,by decide⟩) := by
  have hs : atomSpan ⟨1212,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1212,by decide⟩ = (⟨119433289,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1212,by decide⟩ = (⟨403095997,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1212_0_0j0
  · exact n1212_0_0j1
  · exact n1212_0_0j2
  · exact n1212_0_0j3
  · exact n1212_0_0j4
  · exact n1212_0_0j5
  · exact n1212_0_0j6
  · exact n1212_0_0j7
  · exact n1212_0_0j8
  · exact n1212_0_0j9
  · exact n1212_0_0j10
private theorem n1213_0_0j0 : SpanFeatureComponent (atomOwner ⟨1213,by decide⟩) 113 (⟨403095997,707788800,by decide,by decide⟩ : ℚ) (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1213_0_0v (by simp) n1213_0_0t0
private theorem n1213_0_0j1 : SpanFeatureComponent (atomOwner ⟨1213,by decide⟩) 113 (⟨403095997,707788800,by decide,by decide⟩ : ℚ) (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1213_0_0v (by simp) n1213_0_0t1
private theorem n1213_0_0j2 : SpanFeatureComponent (atomOwner ⟨1213,by decide⟩) 113 (⟨403095997,707788800,by decide,by decide⟩ : ℚ) (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1213_0_0v (by simp) n1213_0_0t2
private theorem n1213_0_0j3 : SpanFeatureComponent (atomOwner ⟨1213,by decide⟩) 113 (⟨403095997,707788800,by decide,by decide⟩ : ℚ) (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1213_0_0v (by simp) n1213_0_0t3
private theorem n1213_0_0j5 : SpanFeatureComponent (atomOwner ⟨1213,by decide⟩) 113 (⟨403095997,707788800,by decide,by decide⟩ : ℚ) (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1213_0_0v (by simp) n1213_0_0t5
private theorem n1213_0_0j6 : SpanFeatureComponent (atomOwner ⟨1213,by decide⟩) 113 (⟨403095997,707788800,by decide,by decide⟩ : ℚ) (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1213_0_0v (fun _ => activeSpan113) n1213_0_0t6
private theorem n1213_0_0j7 : SpanFeatureComponent (atomOwner ⟨1213,by decide⟩) 113 (⟨403095997,707788800,by decide,by decide⟩ : ℚ) (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1213_0_0v (by simp) n1213_0_0t7
private theorem n1213_0_0j8 : SpanFeatureComponent (atomOwner ⟨1213,by decide⟩) 113 (⟨403095997,707788800,by decide,by decide⟩ : ℚ) (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1213_0_0v (by simp) n1213_0_0t8
private theorem n1213_0_0j9 : SpanFeatureComponent (atomOwner ⟨1213,by decide⟩) 113 (⟨403095997,707788800,by decide,by decide⟩ : ℚ) (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1213_0_0v (by simp) n1213_0_0t9
private theorem n1213_1_0j10 : SpanFeatureComponent (atomOwner ⟨1213,by decide⟩) 113 (⟨403095997,707788800,by decide,by decide⟩ : ℚ) (⟨955496977,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1213_1_0v (by simp) n1213_1_0t10
private theorem n1213_1_1j10 : SpanFeatureComponent (atomOwner ⟨1213,by decide⟩) 113 (⟨955496977,1677721600,by decide,by decide⟩ : ℚ) (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1213_1_1v (by simp) n1213_1_1t10
private theorem n1213_0_0j10 : SpanFeatureComponent (atomOwner ⟨1213,by decide⟩) 113 (⟨403095997,707788800,by decide,by decide⟩ : ℚ) (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1213_1_0j10 n1213_1_1j10
private theorem n1213_0_0j4 : SpanFeatureComponent (atomOwner ⟨1213,by decide⟩) 113 (⟨403095997,707788800,by decide,by decide⟩ : ℚ) (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1213_valid endpointValue1214_valid endpointPass1213_4
theorem atomReplay1213 : Numerics.SpanFeatureBounds (atomOwner ⟨1213,by decide⟩) (atomSpan ⟨1213,by decide⟩) (atomLeft ⟨1213,by decide⟩) (atomRight ⟨1213,by decide⟩) := by
  have hs : atomSpan ⟨1213,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1213,by decide⟩ = (⟨403095997,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1213,by decide⟩ = (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1213_0_0j0
  · exact n1213_0_0j1
  · exact n1213_0_0j2
  · exact n1213_0_0j3
  · exact n1213_0_0j4
  · exact n1213_0_0j5
  · exact n1213_0_0j6
  · exact n1213_0_0j7
  · exact n1213_0_0j8
  · exact n1213_0_0j9
  · exact n1213_0_0j10
private theorem n1214_0_0j0 : SpanFeatureComponent (atomOwner ⟨1214,by decide⟩) 113 (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) (⟨233283,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1214_0_0v (by simp) n1214_0_0t0
private theorem n1214_0_0j1 : SpanFeatureComponent (atomOwner ⟨1214,by decide⟩) 113 (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) (⟨233283,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1214_0_0v (by simp) n1214_0_0t1
private theorem n1214_0_0j2 : SpanFeatureComponent (atomOwner ⟨1214,by decide⟩) 113 (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) (⟨233283,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1214_0_0v (by simp) n1214_0_0t2
private theorem n1214_0_0j3 : SpanFeatureComponent (atomOwner ⟨1214,by decide⟩) 113 (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) (⟨233283,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1214_0_0v (by simp) n1214_0_0t3
private theorem n1214_0_0j5 : SpanFeatureComponent (atomOwner ⟨1214,by decide⟩) 113 (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) (⟨233283,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1214_0_0v (by simp) n1214_0_0t5
private theorem n1214_0_0j6 : SpanFeatureComponent (atomOwner ⟨1214,by decide⟩) 113 (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) (⟨233283,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1214_0_0v (fun _ => activeSpan113) n1214_0_0t6
private theorem n1214_0_0j7 : SpanFeatureComponent (atomOwner ⟨1214,by decide⟩) 113 (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) (⟨233283,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1214_0_0v (by simp) n1214_0_0t7
private theorem n1214_0_0j8 : SpanFeatureComponent (atomOwner ⟨1214,by decide⟩) 113 (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) (⟨233283,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1214_0_0v (by simp) n1214_0_0t8
private theorem n1214_0_0j9 : SpanFeatureComponent (atomOwner ⟨1214,by decide⟩) 113 (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) (⟨233283,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1214_0_0v (by simp) n1214_0_0t9
private theorem n1214_1_0j10 : SpanFeatureComponent (atomOwner ⟨1214,by decide⟩) 113 (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) (⟨25798963249,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1214_1_0v (by simp) n1214_1_0t10
private theorem n1214_1_1j10 : SpanFeatureComponent (atomOwner ⟨1214,by decide⟩) 113 (⟨25798963249,45298483200,by decide,by decide⟩ : ℚ) (⟨233283,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1214_1_1v (by simp) n1214_1_1t10
private theorem n1214_0_0j10 : SpanFeatureComponent (atomOwner ⟨1214,by decide⟩) 113 (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) (⟨233283,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1214_1_0j10 n1214_1_1j10
private theorem n1214_0_0j4 : SpanFeatureComponent (atomOwner ⟨1214,by decide⟩) 113 (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) (⟨233283,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1214_valid endpointValue1215_valid endpointPass1214_4
theorem atomReplay1214 : Numerics.SpanFeatureBounds (atomOwner ⟨1214,by decide⟩) (atomSpan ⟨1214,by decide⟩) (atomLeft ⟨1214,by decide⟩) (atomRight ⟨1214,by decide⟩) := by
  have hs : atomSpan ⟨1214,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1214,by decide⟩ = (⟨3224836441,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1214,by decide⟩ = (⟨233283,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1214_0_0j0
  · exact n1214_0_0j1
  · exact n1214_0_0j2
  · exact n1214_0_0j3
  · exact n1214_0_0j4
  · exact n1214_0_0j5
  · exact n1214_0_0j6
  · exact n1214_0_0j7
  · exact n1214_0_0j8
  · exact n1214_0_0j9
  · exact n1214_0_0j10
private theorem n1215_0_0j0 : SpanFeatureComponent (atomOwner ⟨1215,by decide⟩) 113 (⟨233283,409600,by decide,by decide⟩ : ℚ) (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1215_0_0v (by simp) n1215_0_0t0
private theorem n1215_0_0j1 : SpanFeatureComponent (atomOwner ⟨1215,by decide⟩) 113 (⟨233283,409600,by decide,by decide⟩ : ℚ) (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1215_0_0v (by simp) n1215_0_0t1
private theorem n1215_0_0j2 : SpanFeatureComponent (atomOwner ⟨1215,by decide⟩) 113 (⟨233283,409600,by decide,by decide⟩ : ℚ) (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1215_0_0v (by simp) n1215_0_0t2
private theorem n1215_0_0j3 : SpanFeatureComponent (atomOwner ⟨1215,by decide⟩) 113 (⟨233283,409600,by decide,by decide⟩ : ℚ) (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1215_0_0v (by simp) n1215_0_0t3
private theorem n1215_0_0j5 : SpanFeatureComponent (atomOwner ⟨1215,by decide⟩) 113 (⟨233283,409600,by decide,by decide⟩ : ℚ) (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1215_0_0v (by simp) n1215_0_0t5
private theorem n1215_0_0j6 : SpanFeatureComponent (atomOwner ⟨1215,by decide⟩) 113 (⟨233283,409600,by decide,by decide⟩ : ℚ) (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1215_0_0v (fun _ => activeSpan113) n1215_0_0t6
private theorem n1215_0_0j7 : SpanFeatureComponent (atomOwner ⟨1215,by decide⟩) 113 (⟨233283,409600,by decide,by decide⟩ : ℚ) (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1215_0_0v (by simp) n1215_0_0t7
private theorem n1215_0_0j8 : SpanFeatureComponent (atomOwner ⟨1215,by decide⟩) 113 (⟨233283,409600,by decide,by decide⟩ : ℚ) (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1215_0_0v (by simp) n1215_0_0t8
private theorem n1215_0_0j9 : SpanFeatureComponent (atomOwner ⟨1215,by decide⟩) 113 (⟨233283,409600,by decide,by decide⟩ : ℚ) (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1215_0_0v (by simp) n1215_0_0t9
private theorem n1215_1_0j10 : SpanFeatureComponent (atomOwner ⟨1215,by decide⟩) 113 (⟨233283,409600,by decide,by decide⟩ : ℚ) (⟨25799502383,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1215_1_0v (by simp) n1215_1_0t10
private theorem n1215_1_1j10 : SpanFeatureComponent (atomOwner ⟨1215,by decide⟩) 113 (⟨25799502383,45298483200,by decide,by decide⟩ : ℚ) (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1215_1_1v (by simp) n1215_1_1t10
private theorem n1215_0_0j10 : SpanFeatureComponent (atomOwner ⟨1215,by decide⟩) 113 (⟨233283,409600,by decide,by decide⟩ : ℚ) (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1215_1_0j10 n1215_1_1j10
private theorem n1215_0_0j4 : SpanFeatureComponent (atomOwner ⟨1215,by decide⟩) 113 (⟨233283,409600,by decide,by decide⟩ : ℚ) (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1215_valid endpointValue1216_valid endpointPass1215_4
theorem atomReplay1215 : Numerics.SpanFeatureBounds (atomOwner ⟨1215,by decide⟩) (atomSpan ⟨1215,by decide⟩) (atomLeft ⟨1215,by decide⟩) (atomRight ⟨1215,by decide⟩) := by
  have hs : atomSpan ⟨1215,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1215,by decide⟩ = (⟨233283,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1215,by decide⟩ = (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1215_0_0j0
  · exact n1215_0_0j1
  · exact n1215_0_0j2
  · exact n1215_0_0j3
  · exact n1215_0_0j4
  · exact n1215_0_0j5
  · exact n1215_0_0j6
  · exact n1215_0_0j7
  · exact n1215_0_0j8
  · exact n1215_0_0j9
  · exact n1215_0_0j10

theorem replayPart37 : CoversIndices AtomReplayed 1184 1216 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1184 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1184
  · intro h
    exact atomReplay1185
  · intro h
    exact atomReplay1186
  · intro h
    exact atomReplay1187
  · intro h
    exact atomReplay1188
  · intro h
    exact atomReplay1189
  · intro h
    exact atomReplay1190
  · intro h
    exact atomReplay1191
  · intro h
    exact atomReplay1192
  · intro h
    exact atomReplay1193
  · intro h
    exact atomReplay1194
  · intro h
    exact atomReplay1195
  · intro h
    exact atomReplay1196
  · intro h
    exact atomReplay1197
  · intro h
    exact atomReplay1198
  · intro h
    exact atomReplay1199
  · intro h
    exact atomReplay1200
  · intro h
    exact atomReplay1201
  · intro h
    exact atomReplay1202
  · intro h
    exact atomReplay1203
  · intro h
    exact atomReplay1204
  · intro h
    exact atomReplay1205
  · intro h
    exact atomReplay1206
  · intro h
    exact atomReplay1207
  · intro h
    exact atomReplay1208
  · intro h
    exact atomReplay1209
  · intro h
    exact atomReplay1210
  · intro h
    exact atomReplay1211
  · intro h
    exact atomReplay1212
  · intro h
    exact atomReplay1213
  · intro h
    exact atomReplay1214
  · intro h
    exact atomReplay1215
end Frankl.CertificateFeature
