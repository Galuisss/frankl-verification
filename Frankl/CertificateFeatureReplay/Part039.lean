import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part039
import Frankl.CertificateFeatureReplay.Part037
import Frankl.CertificateActiveSets.Part028
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part015
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1248_0_0j0 : SpanFeatureComponent (atomOwner ⟨1248,by decide⟩) 113 (⟨6302069,11059200,by decide,by decide⟩ : ℚ) (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1248_0_0v (by simp) n1248_0_0t0
private theorem n1248_0_0j1 : SpanFeatureComponent (atomOwner ⟨1248,by decide⟩) 113 (⟨6302069,11059200,by decide,by decide⟩ : ℚ) (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1248_0_0v (by simp) n1248_0_0t1
private theorem n1248_0_0j2 : SpanFeatureComponent (atomOwner ⟨1248,by decide⟩) 113 (⟨6302069,11059200,by decide,by decide⟩ : ℚ) (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1248_0_0v (by simp) n1248_0_0t2
private theorem n1248_0_0j3 : SpanFeatureComponent (atomOwner ⟨1248,by decide⟩) 113 (⟨6302069,11059200,by decide,by decide⟩ : ℚ) (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1248_0_0v (by simp) n1248_0_0t3
private theorem n1248_0_0j5 : SpanFeatureComponent (atomOwner ⟨1248,by decide⟩) 113 (⟨6302069,11059200,by decide,by decide⟩ : ℚ) (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1248_0_0v (by simp) n1248_0_0t5
private theorem n1248_0_0j6 : SpanFeatureComponent (atomOwner ⟨1248,by decide⟩) 113 (⟨6302069,11059200,by decide,by decide⟩ : ℚ) (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1248_0_0v (fun _ => activeSpan113) n1248_0_0t6
private theorem n1248_0_0j7 : SpanFeatureComponent (atomOwner ⟨1248,by decide⟩) 113 (⟨6302069,11059200,by decide,by decide⟩ : ℚ) (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1248_0_0v (by simp) n1248_0_0t7
private theorem n1248_0_0j8 : SpanFeatureComponent (atomOwner ⟨1248,by decide⟩) 113 (⟨6302069,11059200,by decide,by decide⟩ : ℚ) (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1248_0_0v (by simp) n1248_0_0t8
private theorem n1248_0_0j9 : SpanFeatureComponent (atomOwner ⟨1248,by decide⟩) 113 (⟨6302069,11059200,by decide,by decide⟩ : ℚ) (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1248_0_0v (by simp) n1248_0_0t9
private theorem n1248_0_0j10 : SpanFeatureComponent (atomOwner ⟨1248,by decide⟩) 113 (⟨6302069,11059200,by decide,by decide⟩ : ℚ) (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1248_0_0v (by simp) n1248_0_0t10
private theorem n1248_0_0j4 : SpanFeatureComponent (atomOwner ⟨1248,by decide⟩) 113 (⟨6302069,11059200,by decide,by decide⟩ : ℚ) (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1248_valid endpointValue1249_valid endpointPass1248_4
theorem atomReplay1248 : Numerics.SpanFeatureBounds (atomOwner ⟨1248,by decide⟩) (atomSpan ⟨1248,by decide⟩) (atomLeft ⟨1248,by decide⟩) (atomRight ⟨1248,by decide⟩) := by
  have hs : atomSpan ⟨1248,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1248,by decide⟩ = (⟨6302069,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1248,by decide⟩ = (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1248_0_0j0
  · exact n1248_0_0j1
  · exact n1248_0_0j2
  · exact n1248_0_0j3
  · exact n1248_0_0j4
  · exact n1248_0_0j5
  · exact n1248_0_0j6
  · exact n1248_0_0j7
  · exact n1248_0_0j8
  · exact n1248_0_0j9
  · exact n1248_0_0j10
private theorem n1249_0_0j0 : SpanFeatureComponent (atomOwner ⟨1249,by decide⟩) 113 (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) (⟨119507413,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1249_0_0v (by simp) n1249_0_0t0
private theorem n1249_0_0j1 : SpanFeatureComponent (atomOwner ⟨1249,by decide⟩) 113 (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) (⟨119507413,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1249_0_0v (by simp) n1249_0_0t1
private theorem n1249_0_0j2 : SpanFeatureComponent (atomOwner ⟨1249,by decide⟩) 113 (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) (⟨119507413,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1249_0_0v (by simp) n1249_0_0t2
private theorem n1249_0_0j3 : SpanFeatureComponent (atomOwner ⟨1249,by decide⟩) 113 (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) (⟨119507413,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1249_0_0v (by simp) n1249_0_0t3
private theorem n1249_0_0j5 : SpanFeatureComponent (atomOwner ⟨1249,by decide⟩) 113 (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) (⟨119507413,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1249_0_0v (by simp) n1249_0_0t5
private theorem n1249_0_0j6 : SpanFeatureComponent (atomOwner ⟨1249,by decide⟩) 113 (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) (⟨119507413,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1249_0_0v (fun _ => activeSpan113) n1249_0_0t6
private theorem n1249_0_0j7 : SpanFeatureComponent (atomOwner ⟨1249,by decide⟩) 113 (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) (⟨119507413,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1249_0_0v (by simp) n1249_0_0t7
private theorem n1249_0_0j8 : SpanFeatureComponent (atomOwner ⟨1249,by decide⟩) 113 (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) (⟨119507413,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1249_0_0v (by simp) n1249_0_0t8
private theorem n1249_0_0j9 : SpanFeatureComponent (atomOwner ⟨1249,by decide⟩) 113 (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) (⟨119507413,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1249_0_0v (by simp) n1249_0_0t9
private theorem n1249_0_0j10 : SpanFeatureComponent (atomOwner ⟨1249,by decide⟩) 113 (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) (⟨119507413,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1249_0_0v (by simp) n1249_0_0t10
private theorem n1249_0_0j4 : SpanFeatureComponent (atomOwner ⟨1249,by decide⟩) 113 (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) (⟨119507413,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1249_valid endpointValue1250_valid endpointPass1249_4
theorem atomReplay1249 : Numerics.SpanFeatureBounds (atomOwner ⟨1249,by decide⟩) (atomSpan ⟨1249,by decide⟩) (atomLeft ⟨1249,by decide⟩) (atomRight ⟨1249,by decide⟩) := by
  have hs : atomSpan ⟨1249,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1249,by decide⟩ = (⟨25813438831,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1249,by decide⟩ = (⟨119507413,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1249_0_0j0
  · exact n1249_0_0j1
  · exact n1249_0_0j2
  · exact n1249_0_0j3
  · exact n1249_0_0j4
  · exact n1249_0_0j5
  · exact n1249_0_0j6
  · exact n1249_0_0j7
  · exact n1249_0_0j8
  · exact n1249_0_0j9
  · exact n1249_0_0j10
private theorem n1250_0_0j0 : SpanFeatureComponent (atomOwner ⟨1250,by decide⟩) 113 (⟨119507413,209715200,by decide,by decide⟩ : ℚ) (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1250_0_0v (by simp) n1250_0_0t0
private theorem n1250_0_0j1 : SpanFeatureComponent (atomOwner ⟨1250,by decide⟩) 113 (⟨119507413,209715200,by decide,by decide⟩ : ℚ) (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1250_0_0v (by simp) n1250_0_0t1
private theorem n1250_0_0j2 : SpanFeatureComponent (atomOwner ⟨1250,by decide⟩) 113 (⟨119507413,209715200,by decide,by decide⟩ : ℚ) (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1250_0_0v (by simp) n1250_0_0t2
private theorem n1250_0_0j3 : SpanFeatureComponent (atomOwner ⟨1250,by decide⟩) 113 (⟨119507413,209715200,by decide,by decide⟩ : ℚ) (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1250_0_0v (by simp) n1250_0_0t3
private theorem n1250_0_0j5 : SpanFeatureComponent (atomOwner ⟨1250,by decide⟩) 113 (⟨119507413,209715200,by decide,by decide⟩ : ℚ) (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1250_0_0v (by simp) n1250_0_0t5
private theorem n1250_0_0j6 : SpanFeatureComponent (atomOwner ⟨1250,by decide⟩) 113 (⟨119507413,209715200,by decide,by decide⟩ : ℚ) (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1250_0_0v (fun _ => activeSpan113) n1250_0_0t6
private theorem n1250_0_0j7 : SpanFeatureComponent (atomOwner ⟨1250,by decide⟩) 113 (⟨119507413,209715200,by decide,by decide⟩ : ℚ) (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1250_0_0v (by simp) n1250_0_0t7
private theorem n1250_0_0j8 : SpanFeatureComponent (atomOwner ⟨1250,by decide⟩) 113 (⟨119507413,209715200,by decide,by decide⟩ : ℚ) (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1250_0_0v (by simp) n1250_0_0t8
private theorem n1250_0_0j9 : SpanFeatureComponent (atomOwner ⟨1250,by decide⟩) 113 (⟨119507413,209715200,by decide,by decide⟩ : ℚ) (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1250_0_0v (by simp) n1250_0_0t9
private theorem n1250_0_0j10 : SpanFeatureComponent (atomOwner ⟨1250,by decide⟩) 113 (⟨119507413,209715200,by decide,by decide⟩ : ℚ) (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1250_0_0v (by simp) n1250_0_0t10
private theorem n1250_0_0j4 : SpanFeatureComponent (atomOwner ⟨1250,by decide⟩) 113 (⟨119507413,209715200,by decide,by decide⟩ : ℚ) (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1250_valid endpointValue1251_valid endpointPass1250_4
theorem atomReplay1250 : Numerics.SpanFeatureBounds (atomOwner ⟨1250,by decide⟩) (atomSpan ⟨1250,by decide⟩) (atomLeft ⟨1250,by decide⟩) (atomRight ⟨1250,by decide⟩) := by
  have hs : atomSpan ⟨1250,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1250,by decide⟩ = (⟨119507413,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1250,by decide⟩ = (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1250_0_0j0
  · exact n1250_0_0j1
  · exact n1250_0_0j2
  · exact n1250_0_0j3
  · exact n1250_0_0j4
  · exact n1250_0_0j5
  · exact n1250_0_0j6
  · exact n1250_0_0j7
  · exact n1250_0_0j8
  · exact n1250_0_0j9
  · exact n1250_0_0j10
private theorem n1251_0_0j0 : SpanFeatureComponent (atomOwner ⟨1251,by decide⟩) 113 (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) (⟨403342507,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1251_0_0v (by simp) n1251_0_0t0
private theorem n1251_0_0j1 : SpanFeatureComponent (atomOwner ⟨1251,by decide⟩) 113 (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) (⟨403342507,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1251_0_0v (by simp) n1251_0_0t1
private theorem n1251_0_0j2 : SpanFeatureComponent (atomOwner ⟨1251,by decide⟩) 113 (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) (⟨403342507,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1251_0_0v (by simp) n1251_0_0t2
private theorem n1251_0_0j3 : SpanFeatureComponent (atomOwner ⟨1251,by decide⟩) 113 (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) (⟨403342507,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1251_0_0v (by simp) n1251_0_0t3
private theorem n1251_0_0j5 : SpanFeatureComponent (atomOwner ⟨1251,by decide⟩) 113 (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) (⟨403342507,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1251_0_0v (by simp) n1251_0_0t5
private theorem n1251_0_0j6 : SpanFeatureComponent (atomOwner ⟨1251,by decide⟩) 113 (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) (⟨403342507,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1251_0_0v (fun _ => activeSpan113) n1251_0_0t6
private theorem n1251_0_0j7 : SpanFeatureComponent (atomOwner ⟨1251,by decide⟩) 113 (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) (⟨403342507,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1251_0_0v (by simp) n1251_0_0t7
private theorem n1251_0_0j8 : SpanFeatureComponent (atomOwner ⟨1251,by decide⟩) 113 (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) (⟨403342507,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1251_0_0v (by simp) n1251_0_0t8
private theorem n1251_0_0j9 : SpanFeatureComponent (atomOwner ⟨1251,by decide⟩) 113 (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) (⟨403342507,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1251_0_0v (by simp) n1251_0_0t9
private theorem n1251_0_0j10 : SpanFeatureComponent (atomOwner ⟨1251,by decide⟩) 113 (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) (⟨403342507,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1251_0_0v (by simp) n1251_0_0t10
private theorem n1251_0_0j4 : SpanFeatureComponent (atomOwner ⟨1251,by decide⟩) 113 (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) (⟨403342507,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1251_valid endpointValue1252_valid endpointPass1251_4
theorem atomReplay1251 : Numerics.SpanFeatureBounds (atomOwner ⟨1251,by decide⟩) (atomSpan ⟨1251,by decide⟩) (atomLeft ⟨1251,by decide⟩) (atomRight ⟨1251,by decide⟩) := by
  have hs : atomSpan ⟨1251,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1251,by decide⟩ = (⟨25813761749,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1251,by decide⟩ = (⟨403342507,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1251_0_0j0
  · exact n1251_0_0j1
  · exact n1251_0_0j2
  · exact n1251_0_0j3
  · exact n1251_0_0j4
  · exact n1251_0_0j5
  · exact n1251_0_0j6
  · exact n1251_0_0j7
  · exact n1251_0_0j8
  · exact n1251_0_0j9
  · exact n1251_0_0j10
private theorem n1252_0_0j0 : SpanFeatureComponent (atomOwner ⟨1252,by decide⟩) 113 (⟨403342507,707788800,by decide,by decide⟩ : ℚ) (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1252_0_0v (by simp) n1252_0_0t0
private theorem n1252_0_0j1 : SpanFeatureComponent (atomOwner ⟨1252,by decide⟩) 113 (⟨403342507,707788800,by decide,by decide⟩ : ℚ) (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1252_0_0v (by simp) n1252_0_0t1
private theorem n1252_0_0j2 : SpanFeatureComponent (atomOwner ⟨1252,by decide⟩) 113 (⟨403342507,707788800,by decide,by decide⟩ : ℚ) (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1252_0_0v (by simp) n1252_0_0t2
private theorem n1252_0_0j3 : SpanFeatureComponent (atomOwner ⟨1252,by decide⟩) 113 (⟨403342507,707788800,by decide,by decide⟩ : ℚ) (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1252_0_0v (by simp) n1252_0_0t3
private theorem n1252_0_0j5 : SpanFeatureComponent (atomOwner ⟨1252,by decide⟩) 113 (⟨403342507,707788800,by decide,by decide⟩ : ℚ) (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1252_0_0v (by simp) n1252_0_0t5
private theorem n1252_0_0j6 : SpanFeatureComponent (atomOwner ⟨1252,by decide⟩) 113 (⟨403342507,707788800,by decide,by decide⟩ : ℚ) (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1252_0_0v (fun _ => activeSpan113) n1252_0_0t6
private theorem n1252_0_0j7 : SpanFeatureComponent (atomOwner ⟨1252,by decide⟩) 113 (⟨403342507,707788800,by decide,by decide⟩ : ℚ) (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1252_0_0v (by simp) n1252_0_0t7
private theorem n1252_0_0j8 : SpanFeatureComponent (atomOwner ⟨1252,by decide⟩) 113 (⟨403342507,707788800,by decide,by decide⟩ : ℚ) (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1252_0_0v (by simp) n1252_0_0t8
private theorem n1252_0_0j9 : SpanFeatureComponent (atomOwner ⟨1252,by decide⟩) 113 (⟨403342507,707788800,by decide,by decide⟩ : ℚ) (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1252_0_0v (by simp) n1252_0_0t9
private theorem n1252_0_0j10 : SpanFeatureComponent (atomOwner ⟨1252,by decide⟩) 113 (⟨403342507,707788800,by decide,by decide⟩ : ℚ) (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1252_0_0v (by simp) n1252_0_0t10
private theorem n1252_0_0j4 : SpanFeatureComponent (atomOwner ⟨1252,by decide⟩) 113 (⟨403342507,707788800,by decide,by decide⟩ : ℚ) (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1252_valid endpointValue1253_valid endpointPass1252_4
theorem atomReplay1252 : Numerics.SpanFeatureBounds (atomOwner ⟨1252,by decide⟩) (atomSpan ⟨1252,by decide⟩) (atomLeft ⟨1252,by decide⟩) (atomRight ⟨1252,by decide⟩) := by
  have hs : atomSpan ⟨1252,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1252,by decide⟩ = (⟨403342507,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1252,by decide⟩ = (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1252_0_0j0
  · exact n1252_0_0j1
  · exact n1252_0_0j2
  · exact n1252_0_0j3
  · exact n1252_0_0j4
  · exact n1252_0_0j5
  · exact n1252_0_0j6
  · exact n1252_0_0j7
  · exact n1252_0_0j8
  · exact n1252_0_0j9
  · exact n1252_0_0j10
private theorem n1253_0_0j0 : SpanFeatureComponent (atomOwner ⟨1253,by decide⟩) 113 (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1253_0_0v (by simp) n1253_0_0t0
private theorem n1253_0_0j1 : SpanFeatureComponent (atomOwner ⟨1253,by decide⟩) 113 (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1253_0_0v (by simp) n1253_0_0t1
private theorem n1253_0_0j2 : SpanFeatureComponent (atomOwner ⟨1253,by decide⟩) 113 (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1253_0_0v (by simp) n1253_0_0t2
private theorem n1253_0_0j3 : SpanFeatureComponent (atomOwner ⟨1253,by decide⟩) 113 (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1253_0_0v (by simp) n1253_0_0t3
private theorem n1253_0_0j5 : SpanFeatureComponent (atomOwner ⟨1253,by decide⟩) 113 (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1253_0_0v (by simp) n1253_0_0t5
private theorem n1253_0_0j6 : SpanFeatureComponent (atomOwner ⟨1253,by decide⟩) 113 (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1253_0_0v (fun _ => activeSpan113) n1253_0_0t6
private theorem n1253_0_0j7 : SpanFeatureComponent (atomOwner ⟨1253,by decide⟩) 113 (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1253_0_0v (by simp) n1253_0_0t7
private theorem n1253_0_0j8 : SpanFeatureComponent (atomOwner ⟨1253,by decide⟩) 113 (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1253_0_0v (by simp) n1253_0_0t8
private theorem n1253_0_0j9 : SpanFeatureComponent (atomOwner ⟨1253,by decide⟩) 113 (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1253_0_0v (by simp) n1253_0_0t9
private theorem n1253_0_0j10 : SpanFeatureComponent (atomOwner ⟨1253,by decide⟩) 113 (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1253_0_0v (by simp) n1253_0_0t10
private theorem n1253_0_0j4 : SpanFeatureComponent (atomOwner ⟨1253,by decide⟩) 113 (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1253_valid endpointValue1254_valid endpointPass1253_4
theorem atomReplay1253 : Numerics.SpanFeatureBounds (atomOwner ⟨1253,by decide⟩) (atomSpan ⟨1253,by decide⟩) (atomLeft ⟨1253,by decide⟩) (atomRight ⟨1253,by decide⟩) := by
  have hs : atomSpan ⟨1253,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1253,by decide⟩ = (⟨956076937,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1253,by decide⟩ = (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1253_0_0j0
  · exact n1253_0_0j1
  · exact n1253_0_0j2
  · exact n1253_0_0j3
  · exact n1253_0_0j4
  · exact n1253_0_0j5
  · exact n1253_0_0j6
  · exact n1253_0_0j7
  · exact n1253_0_0j8
  · exact n1253_0_0j9
  · exact n1253_0_0j10
private theorem n1254_0_0j0 : SpanFeatureComponent (atomOwner ⟨1254,by decide⟩) 113 (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1254_0_0v (by simp) n1254_0_0t0
private theorem n1254_0_0j1 : SpanFeatureComponent (atomOwner ⟨1254,by decide⟩) 113 (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1254_0_0v (by simp) n1254_0_0t1
private theorem n1254_0_0j2 : SpanFeatureComponent (atomOwner ⟨1254,by decide⟩) 113 (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1254_0_0v (by simp) n1254_0_0t2
private theorem n1254_0_0j3 : SpanFeatureComponent (atomOwner ⟨1254,by decide⟩) 113 (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1254_0_0v (by simp) n1254_0_0t3
private theorem n1254_0_0j5 : SpanFeatureComponent (atomOwner ⟨1254,by decide⟩) 113 (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1254_0_0v (by simp) n1254_0_0t5
private theorem n1254_0_0j6 : SpanFeatureComponent (atomOwner ⟨1254,by decide⟩) 113 (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1254_0_0v (fun _ => activeSpan113) n1254_0_0t6
private theorem n1254_0_0j7 : SpanFeatureComponent (atomOwner ⟨1254,by decide⟩) 113 (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1254_0_0v (by simp) n1254_0_0t7
private theorem n1254_0_0j8 : SpanFeatureComponent (atomOwner ⟨1254,by decide⟩) 113 (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1254_0_0v (by simp) n1254_0_0t8
private theorem n1254_0_0j9 : SpanFeatureComponent (atomOwner ⟨1254,by decide⟩) 113 (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1254_0_0v (by simp) n1254_0_0t9
private theorem n1254_0_0j10 : SpanFeatureComponent (atomOwner ⟨1254,by decide⟩) 113 (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1254_0_0v (by simp) n1254_0_0t10
private theorem n1254_0_0j4 : SpanFeatureComponent (atomOwner ⟨1254,by decide⟩) 113 (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1254_valid endpointValue1255_valid endpointPass1254_4
theorem atomReplay1254 : Numerics.SpanFeatureBounds (atomOwner ⟨1254,by decide⟩) (atomSpan ⟨1254,by decide⟩) (atomLeft ⟨1254,by decide⟩) (atomRight ⟨1254,by decide⟩) := by
  have hs : atomSpan ⟨1254,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1254,by decide⟩ = (⟨3226779037,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1254,by decide⟩ = (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1254_0_0j0
  · exact n1254_0_0j1
  · exact n1254_0_0j2
  · exact n1254_0_0j3
  · exact n1254_0_0j4
  · exact n1254_0_0j5
  · exact n1254_0_0j6
  · exact n1254_0_0j7
  · exact n1254_0_0j8
  · exact n1254_0_0j9
  · exact n1254_0_0j10
private theorem n1255_0_0j0 : SpanFeatureComponent (atomOwner ⟨1255,by decide⟩) 113 (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) (⟨1867371,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1255_0_0v (by simp) n1255_0_0t0
private theorem n1255_0_0j1 : SpanFeatureComponent (atomOwner ⟨1255,by decide⟩) 113 (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) (⟨1867371,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1255_0_0v (by simp) n1255_0_0t1
private theorem n1255_0_0j2 : SpanFeatureComponent (atomOwner ⟨1255,by decide⟩) 113 (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) (⟨1867371,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1255_0_0v (by simp) n1255_0_0t2
private theorem n1255_0_0j3 : SpanFeatureComponent (atomOwner ⟨1255,by decide⟩) 113 (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) (⟨1867371,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1255_0_0v (by simp) n1255_0_0t3
private theorem n1255_0_0j5 : SpanFeatureComponent (atomOwner ⟨1255,by decide⟩) 113 (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) (⟨1867371,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1255_0_0v (by simp) n1255_0_0t5
private theorem n1255_0_0j6 : SpanFeatureComponent (atomOwner ⟨1255,by decide⟩) 113 (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) (⟨1867371,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1255_0_0v (fun _ => activeSpan113) n1255_0_0t6
private theorem n1255_0_0j7 : SpanFeatureComponent (atomOwner ⟨1255,by decide⟩) 113 (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) (⟨1867371,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1255_0_0v (by simp) n1255_0_0t7
private theorem n1255_0_0j8 : SpanFeatureComponent (atomOwner ⟨1255,by decide⟩) 113 (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) (⟨1867371,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1255_0_0v (by simp) n1255_0_0t8
private theorem n1255_0_0j9 : SpanFeatureComponent (atomOwner ⟨1255,by decide⟩) 113 (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) (⟨1867371,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1255_0_0v (by simp) n1255_0_0t9
private theorem n1255_0_0j10 : SpanFeatureComponent (atomOwner ⟨1255,by decide⟩) 113 (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) (⟨1867371,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1255_0_0v (by simp) n1255_0_0t10
private theorem n1255_0_0j4 : SpanFeatureComponent (atomOwner ⟨1255,by decide⟩) 113 (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) (⟨1867371,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1255_valid endpointValue1256_valid endpointPass1255_4
theorem atomReplay1255 : Numerics.SpanFeatureBounds (atomOwner ⟨1255,by decide⟩) (atomSpan ⟨1255,by decide⟩) (atomLeft ⟨1255,by decide⟩) (atomRight ⟨1255,by decide⟩) := by
  have hs : atomSpan ⟨1255,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1255,by decide⟩ = (⟨25814385433,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1255,by decide⟩ = (⟨1867371,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1255_0_0j0
  · exact n1255_0_0j1
  · exact n1255_0_0j2
  · exact n1255_0_0j3
  · exact n1255_0_0j4
  · exact n1255_0_0j5
  · exact n1255_0_0j6
  · exact n1255_0_0j7
  · exact n1255_0_0j8
  · exact n1255_0_0j9
  · exact n1255_0_0j10
private theorem n1256_0_0j0 : SpanFeatureComponent (atomOwner ⟨1256,by decide⟩) 113 (⟨1867371,3276800,by decide,by decide⟩ : ℚ) (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1256_0_0v (by simp) n1256_0_0t0
private theorem n1256_0_0j1 : SpanFeatureComponent (atomOwner ⟨1256,by decide⟩) 113 (⟨1867371,3276800,by decide,by decide⟩ : ℚ) (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1256_0_0v (by simp) n1256_0_0t1
private theorem n1256_0_0j2 : SpanFeatureComponent (atomOwner ⟨1256,by decide⟩) 113 (⟨1867371,3276800,by decide,by decide⟩ : ℚ) (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1256_0_0v (by simp) n1256_0_0t2
private theorem n1256_0_0j3 : SpanFeatureComponent (atomOwner ⟨1256,by decide⟩) 113 (⟨1867371,3276800,by decide,by decide⟩ : ℚ) (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1256_0_0v (by simp) n1256_0_0t3
private theorem n1256_0_0j5 : SpanFeatureComponent (atomOwner ⟨1256,by decide⟩) 113 (⟨1867371,3276800,by decide,by decide⟩ : ℚ) (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1256_0_0v (by simp) n1256_0_0t5
private theorem n1256_0_0j6 : SpanFeatureComponent (atomOwner ⟨1256,by decide⟩) 113 (⟨1867371,3276800,by decide,by decide⟩ : ℚ) (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1256_0_0v (fun _ => activeSpan113) n1256_0_0t6
private theorem n1256_0_0j7 : SpanFeatureComponent (atomOwner ⟨1256,by decide⟩) 113 (⟨1867371,3276800,by decide,by decide⟩ : ℚ) (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1256_0_0v (by simp) n1256_0_0t7
private theorem n1256_0_0j8 : SpanFeatureComponent (atomOwner ⟨1256,by decide⟩) 113 (⟨1867371,3276800,by decide,by decide⟩ : ℚ) (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1256_0_0v (by simp) n1256_0_0t8
private theorem n1256_0_0j9 : SpanFeatureComponent (atomOwner ⟨1256,by decide⟩) 113 (⟨1867371,3276800,by decide,by decide⟩ : ℚ) (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1256_0_0v (by simp) n1256_0_0t9
private theorem n1256_0_0j10 : SpanFeatureComponent (atomOwner ⟨1256,by decide⟩) 113 (⟨1867371,3276800,by decide,by decide⟩ : ℚ) (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1256_0_0v (by simp) n1256_0_0t10
private theorem n1256_0_0j4 : SpanFeatureComponent (atomOwner ⟨1256,by decide⟩) 113 (⟨1867371,3276800,by decide,by decide⟩ : ℚ) (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1256_valid endpointValue1257_valid endpointPass1256_4
theorem atomReplay1256 : Numerics.SpanFeatureBounds (atomOwner ⟨1256,by decide⟩) (atomSpan ⟨1256,by decide⟩) (atomLeft ⟨1256,by decide⟩) (atomRight ⟨1256,by decide⟩) := by
  have hs : atomSpan ⟨1256,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1256,by decide⟩ = (⟨1867371,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1256,by decide⟩ = (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1256_0_0j0
  · exact n1256_0_0j1
  · exact n1256_0_0j2
  · exact n1256_0_0j3
  · exact n1256_0_0j4
  · exact n1256_0_0j5
  · exact n1256_0_0j6
  · exact n1256_0_0j7
  · exact n1256_0_0j8
  · exact n1256_0_0j9
  · exact n1256_0_0j10
private theorem n1257_0_0j0 : SpanFeatureComponent (atomOwner ⟨1257,by decide⟩) 113 (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1257_0_0v (by simp) n1257_0_0t0
private theorem n1257_0_0j1 : SpanFeatureComponent (atomOwner ⟨1257,by decide⟩) 113 (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1257_0_0v (by simp) n1257_0_0t1
private theorem n1257_0_0j2 : SpanFeatureComponent (atomOwner ⟨1257,by decide⟩) 113 (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1257_0_0v (by simp) n1257_0_0t2
private theorem n1257_0_0j3 : SpanFeatureComponent (atomOwner ⟨1257,by decide⟩) 113 (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1257_0_0v (by simp) n1257_0_0t3
private theorem n1257_0_0j5 : SpanFeatureComponent (atomOwner ⟨1257,by decide⟩) 113 (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1257_0_0v (by simp) n1257_0_0t5
private theorem n1257_0_0j6 : SpanFeatureComponent (atomOwner ⟨1257,by decide⟩) 113 (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1257_0_0v (fun _ => activeSpan113) n1257_0_0t6
private theorem n1257_0_0j7 : SpanFeatureComponent (atomOwner ⟨1257,by decide⟩) 113 (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1257_0_0v (by simp) n1257_0_0t7
private theorem n1257_0_0j8 : SpanFeatureComponent (atomOwner ⟨1257,by decide⟩) 113 (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1257_0_0v (by simp) n1257_0_0t8
private theorem n1257_0_0j9 : SpanFeatureComponent (atomOwner ⟨1257,by decide⟩) 113 (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1257_0_0v (by simp) n1257_0_0t9
private theorem n1257_0_0j10 : SpanFeatureComponent (atomOwner ⟨1257,by decide⟩) 113 (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1257_0_0v (by simp) n1257_0_0t10
private theorem n1257_0_0j4 : SpanFeatureComponent (atomOwner ⟨1257,by decide⟩) 113 (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1257_valid endpointValue1258_valid endpointPass1257_4
theorem atomReplay1257 : Numerics.SpanFeatureBounds (atomOwner ⟨1257,by decide⟩) (atomSpan ⟨1257,by decide⟩) (atomLeft ⟨1257,by decide⟩) (atomRight ⟨1257,by decide⟩) := by
  have hs : atomSpan ⟨1257,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1257,by decide⟩ = (⟨25814686103,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1257,by decide⟩ = (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1257_0_0j0
  · exact n1257_0_0j1
  · exact n1257_0_0j2
  · exact n1257_0_0j3
  · exact n1257_0_0j4
  · exact n1257_0_0j5
  · exact n1257_0_0j6
  · exact n1257_0_0j7
  · exact n1257_0_0j8
  · exact n1257_0_0j9
  · exact n1257_0_0j10
private theorem n1258_0_0j0 : SpanFeatureComponent (atomOwner ⟨1258,by decide⟩) 113 (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1258_0_0v (by simp) n1258_0_0t0
private theorem n1258_0_0j1 : SpanFeatureComponent (atomOwner ⟨1258,by decide⟩) 113 (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1258_0_0v (by simp) n1258_0_0t1
private theorem n1258_0_0j2 : SpanFeatureComponent (atomOwner ⟨1258,by decide⟩) 113 (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1258_0_0v (by simp) n1258_0_0t2
private theorem n1258_0_0j3 : SpanFeatureComponent (atomOwner ⟨1258,by decide⟩) 113 (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1258_0_0v (by simp) n1258_0_0t3
private theorem n1258_0_0j5 : SpanFeatureComponent (atomOwner ⟨1258,by decide⟩) 113 (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1258_0_0v (by simp) n1258_0_0t5
private theorem n1258_0_0j6 : SpanFeatureComponent (atomOwner ⟨1258,by decide⟩) 113 (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1258_0_0v (fun _ => activeSpan113) n1258_0_0t6
private theorem n1258_0_0j7 : SpanFeatureComponent (atomOwner ⟨1258,by decide⟩) 113 (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1258_0_0v (by simp) n1258_0_0t7
private theorem n1258_0_0j8 : SpanFeatureComponent (atomOwner ⟨1258,by decide⟩) 113 (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1258_0_0v (by simp) n1258_0_0t8
private theorem n1258_0_0j9 : SpanFeatureComponent (atomOwner ⟨1258,by decide⟩) 113 (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1258_0_0v (by simp) n1258_0_0t9
private theorem n1258_0_0j10 : SpanFeatureComponent (atomOwner ⟨1258,by decide⟩) 113 (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1258_0_0v (by simp) n1258_0_0t10
private theorem n1258_0_0j4 : SpanFeatureComponent (atomOwner ⟨1258,by decide⟩) 113 (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1258_valid endpointValue1259_valid endpointPass1258_4
theorem atomReplay1258 : Numerics.SpanFeatureBounds (atomOwner ⟨1258,by decide⟩) (atomSpan ⟨1258,by decide⟩) (atomLeft ⟨1258,by decide⟩) (atomRight ⟨1258,by decide⟩) := by
  have hs : atomSpan ⟨1258,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1258,by decide⟩ = (⟨3226854203,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1258,by decide⟩ = (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1258_0_0j0
  · exact n1258_0_0j1
  · exact n1258_0_0j2
  · exact n1258_0_0j3
  · exact n1258_0_0j4
  · exact n1258_0_0j5
  · exact n1258_0_0j6
  · exact n1258_0_0j7
  · exact n1258_0_0j8
  · exact n1258_0_0j9
  · exact n1258_0_0j10
private theorem n1259_0_0j0 : SpanFeatureComponent (atomOwner ⟨1259,by decide⟩) 113 (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) (⟨403361297,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1259_0_0v (by simp) n1259_0_0t0
private theorem n1259_0_0j1 : SpanFeatureComponent (atomOwner ⟨1259,by decide⟩) 113 (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) (⟨403361297,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1259_0_0v (by simp) n1259_0_0t1
private theorem n1259_0_0j2 : SpanFeatureComponent (atomOwner ⟨1259,by decide⟩) 113 (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) (⟨403361297,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1259_0_0v (by simp) n1259_0_0t2
private theorem n1259_0_0j3 : SpanFeatureComponent (atomOwner ⟨1259,by decide⟩) 113 (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) (⟨403361297,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1259_0_0v (by simp) n1259_0_0t3
private theorem n1259_0_0j5 : SpanFeatureComponent (atomOwner ⟨1259,by decide⟩) 113 (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) (⟨403361297,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1259_0_0v (by simp) n1259_0_0t5
private theorem n1259_0_0j6 : SpanFeatureComponent (atomOwner ⟨1259,by decide⟩) 113 (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) (⟨403361297,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1259_0_0v (fun _ => activeSpan113) n1259_0_0t6
private theorem n1259_0_0j7 : SpanFeatureComponent (atomOwner ⟨1259,by decide⟩) 113 (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) (⟨403361297,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1259_0_0v (by simp) n1259_0_0t7
private theorem n1259_0_0j8 : SpanFeatureComponent (atomOwner ⟨1259,by decide⟩) 113 (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) (⟨403361297,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1259_0_0v (by simp) n1259_0_0t8
private theorem n1259_0_0j9 : SpanFeatureComponent (atomOwner ⟨1259,by decide⟩) 113 (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) (⟨403361297,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1259_0_0v (by simp) n1259_0_0t9
private theorem n1259_0_0j10 : SpanFeatureComponent (atomOwner ⟨1259,by decide⟩) 113 (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) (⟨403361297,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1259_0_0v (by simp) n1259_0_0t10
private theorem n1259_0_0j4 : SpanFeatureComponent (atomOwner ⟨1259,by decide⟩) 113 (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) (⟨403361297,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1259_valid endpointValue1260_valid endpointPass1259_4
theorem atomReplay1259 : Numerics.SpanFeatureBounds (atomOwner ⟨1259,by decide⟩) (atomSpan ⟨1259,by decide⟩) (atomLeft ⟨1259,by decide⟩) (atomRight ⟨1259,by decide⟩) := by
  have hs : atomSpan ⟨1259,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1259,by decide⟩ = (⟨956110343,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1259,by decide⟩ = (⟨403361297,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1259_0_0j0
  · exact n1259_0_0j1
  · exact n1259_0_0j2
  · exact n1259_0_0j3
  · exact n1259_0_0j4
  · exact n1259_0_0j5
  · exact n1259_0_0j6
  · exact n1259_0_0j7
  · exact n1259_0_0j8
  · exact n1259_0_0j9
  · exact n1259_0_0j10
private theorem n1260_0_0j0 : SpanFeatureComponent (atomOwner ⟨1260,by decide⟩) 113 (⟨403361297,707788800,by decide,by decide⟩ : ℚ) (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1260_0_0v (by simp) n1260_0_0t0
private theorem n1260_0_0j1 : SpanFeatureComponent (atomOwner ⟨1260,by decide⟩) 113 (⟨403361297,707788800,by decide,by decide⟩ : ℚ) (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1260_0_0v (by simp) n1260_0_0t1
private theorem n1260_0_0j2 : SpanFeatureComponent (atomOwner ⟨1260,by decide⟩) 113 (⟨403361297,707788800,by decide,by decide⟩ : ℚ) (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1260_0_0v (by simp) n1260_0_0t2
private theorem n1260_0_0j3 : SpanFeatureComponent (atomOwner ⟨1260,by decide⟩) 113 (⟨403361297,707788800,by decide,by decide⟩ : ℚ) (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1260_0_0v (by simp) n1260_0_0t3
private theorem n1260_0_0j5 : SpanFeatureComponent (atomOwner ⟨1260,by decide⟩) 113 (⟨403361297,707788800,by decide,by decide⟩ : ℚ) (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1260_0_0v (by simp) n1260_0_0t5
private theorem n1260_0_0j6 : SpanFeatureComponent (atomOwner ⟨1260,by decide⟩) 113 (⟨403361297,707788800,by decide,by decide⟩ : ℚ) (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1260_0_0v (fun _ => activeSpan113) n1260_0_0t6
private theorem n1260_0_0j7 : SpanFeatureComponent (atomOwner ⟨1260,by decide⟩) 113 (⟨403361297,707788800,by decide,by decide⟩ : ℚ) (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1260_0_0v (by simp) n1260_0_0t7
private theorem n1260_0_0j8 : SpanFeatureComponent (atomOwner ⟨1260,by decide⟩) 113 (⟨403361297,707788800,by decide,by decide⟩ : ℚ) (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1260_0_0v (by simp) n1260_0_0t8
private theorem n1260_0_0j9 : SpanFeatureComponent (atomOwner ⟨1260,by decide⟩) 113 (⟨403361297,707788800,by decide,by decide⟩ : ℚ) (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1260_0_0v (by simp) n1260_0_0t9
private theorem n1260_0_0j10 : SpanFeatureComponent (atomOwner ⟨1260,by decide⟩) 113 (⟨403361297,707788800,by decide,by decide⟩ : ℚ) (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1260_0_0v (by simp) n1260_0_0t10
private theorem n1260_0_0j4 : SpanFeatureComponent (atomOwner ⟨1260,by decide⟩) 113 (⟨403361297,707788800,by decide,by decide⟩ : ℚ) (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1260_valid endpointValue1261_valid endpointPass1260_4
theorem atomReplay1260 : Numerics.SpanFeatureBounds (atomOwner ⟨1260,by decide⟩) (atomSpan ⟨1260,by decide⟩) (atomLeft ⟨1260,by decide⟩) (atomRight ⟨1260,by decide⟩) := by
  have hs : atomSpan ⟨1260,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1260,by decide⟩ = (⟨403361297,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1260,by decide⟩ = (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1260_0_0j0
  · exact n1260_0_0j1
  · exact n1260_0_0j2
  · exact n1260_0_0j3
  · exact n1260_0_0j4
  · exact n1260_0_0j5
  · exact n1260_0_0j6
  · exact n1260_0_0j7
  · exact n1260_0_0j8
  · exact n1260_0_0j9
  · exact n1260_0_0j10
private theorem n1261_0_0j0 : SpanFeatureComponent (atomOwner ⟨1261,by decide⟩) 113 (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) (⟨119515763,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1261_0_0v (by simp) n1261_0_0t0
private theorem n1261_0_0j1 : SpanFeatureComponent (atomOwner ⟨1261,by decide⟩) 113 (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) (⟨119515763,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1261_0_0v (by simp) n1261_0_0t1
private theorem n1261_0_0j2 : SpanFeatureComponent (atomOwner ⟨1261,by decide⟩) 113 (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) (⟨119515763,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1261_0_0v (by simp) n1261_0_0t2
private theorem n1261_0_0j3 : SpanFeatureComponent (atomOwner ⟨1261,by decide⟩) 113 (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) (⟨119515763,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1261_0_0v (by simp) n1261_0_0t3
private theorem n1261_0_0j5 : SpanFeatureComponent (atomOwner ⟨1261,by decide⟩) 113 (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) (⟨119515763,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1261_0_0v (by simp) n1261_0_0t5
private theorem n1261_0_0j6 : SpanFeatureComponent (atomOwner ⟨1261,by decide⟩) 113 (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) (⟨119515763,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1261_0_0v (fun _ => activeSpan113) n1261_0_0t6
private theorem n1261_0_0j7 : SpanFeatureComponent (atomOwner ⟨1261,by decide⟩) 113 (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) (⟨119515763,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1261_0_0v (by simp) n1261_0_0t7
private theorem n1261_0_0j8 : SpanFeatureComponent (atomOwner ⟨1261,by decide⟩) 113 (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) (⟨119515763,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1261_0_0v (by simp) n1261_0_0t8
private theorem n1261_0_0j9 : SpanFeatureComponent (atomOwner ⟨1261,by decide⟩) 113 (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) (⟨119515763,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1261_0_0v (by simp) n1261_0_0t9
private theorem n1261_0_0j10 : SpanFeatureComponent (atomOwner ⟨1261,by decide⟩) 113 (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) (⟨119515763,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1261_0_0v (by simp) n1261_0_0t10
private theorem n1261_0_0j4 : SpanFeatureComponent (atomOwner ⟨1261,by decide⟩) 113 (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) (⟨119515763,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1261_valid endpointValue1262_valid endpointPass1261_4
theorem atomReplay1261 : Numerics.SpanFeatureBounds (atomOwner ⟨1261,by decide⟩) (atomSpan ⟨1261,by decide⟩) (atomLeft ⟨1261,by decide⟩) (atomRight ⟨1261,by decide⟩) := by
  have hs : atomSpan ⟨1261,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1261,by decide⟩ = (⟨25815264859,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1261,by decide⟩ = (⟨119515763,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1261_0_0j0
  · exact n1261_0_0j1
  · exact n1261_0_0j2
  · exact n1261_0_0j3
  · exact n1261_0_0j4
  · exact n1261_0_0j5
  · exact n1261_0_0j6
  · exact n1261_0_0j7
  · exact n1261_0_0j8
  · exact n1261_0_0j9
  · exact n1261_0_0j10
private theorem n1262_0_0j0 : SpanFeatureComponent (atomOwner ⟨1262,by decide⟩) 113 (⟨119515763,209715200,by decide,by decide⟩ : ℚ) (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1262_0_0v (by simp) n1262_0_0t0
private theorem n1262_0_0j1 : SpanFeatureComponent (atomOwner ⟨1262,by decide⟩) 113 (⟨119515763,209715200,by decide,by decide⟩ : ℚ) (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1262_0_0v (by simp) n1262_0_0t1
private theorem n1262_0_0j2 : SpanFeatureComponent (atomOwner ⟨1262,by decide⟩) 113 (⟨119515763,209715200,by decide,by decide⟩ : ℚ) (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1262_0_0v (by simp) n1262_0_0t2
private theorem n1262_0_0j3 : SpanFeatureComponent (atomOwner ⟨1262,by decide⟩) 113 (⟨119515763,209715200,by decide,by decide⟩ : ℚ) (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1262_0_0v (by simp) n1262_0_0t3
private theorem n1262_0_0j5 : SpanFeatureComponent (atomOwner ⟨1262,by decide⟩) 113 (⟨119515763,209715200,by decide,by decide⟩ : ℚ) (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1262_0_0v (by simp) n1262_0_0t5
private theorem n1262_0_0j6 : SpanFeatureComponent (atomOwner ⟨1262,by decide⟩) 113 (⟨119515763,209715200,by decide,by decide⟩ : ℚ) (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1262_0_0v (fun _ => activeSpan113) n1262_0_0t6
private theorem n1262_0_0j7 : SpanFeatureComponent (atomOwner ⟨1262,by decide⟩) 113 (⟨119515763,209715200,by decide,by decide⟩ : ℚ) (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1262_0_0v (by simp) n1262_0_0t7
private theorem n1262_0_0j8 : SpanFeatureComponent (atomOwner ⟨1262,by decide⟩) 113 (⟨119515763,209715200,by decide,by decide⟩ : ℚ) (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1262_0_0v (by simp) n1262_0_0t8
private theorem n1262_0_0j9 : SpanFeatureComponent (atomOwner ⟨1262,by decide⟩) 113 (⟨119515763,209715200,by decide,by decide⟩ : ℚ) (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1262_0_0v (by simp) n1262_0_0t9
private theorem n1262_0_0j10 : SpanFeatureComponent (atomOwner ⟨1262,by decide⟩) 113 (⟨119515763,209715200,by decide,by decide⟩ : ℚ) (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1262_0_0v (by simp) n1262_0_0t10
private theorem n1262_0_0j4 : SpanFeatureComponent (atomOwner ⟨1262,by decide⟩) 113 (⟨119515763,209715200,by decide,by decide⟩ : ℚ) (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1262_valid endpointValue1263_valid endpointPass1262_4
theorem atomReplay1262 : Numerics.SpanFeatureBounds (atomOwner ⟨1262,by decide⟩) (atomSpan ⟨1262,by decide⟩) (atomLeft ⟨1262,by decide⟩) (atomRight ⟨1262,by decide⟩) := by
  have hs : atomSpan ⟨1262,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1262,by decide⟩ = (⟨119515763,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1262,by decide⟩ = (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1262_0_0j0
  · exact n1262_0_0j1
  · exact n1262_0_0j2
  · exact n1262_0_0j3
  · exact n1262_0_0j4
  · exact n1262_0_0j5
  · exact n1262_0_0j6
  · exact n1262_0_0j7
  · exact n1262_0_0j8
  · exact n1262_0_0j9
  · exact n1262_0_0j10
private theorem n1263_0_0j0 : SpanFeatureComponent (atomOwner ⟨1263,by decide⟩) 113 (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) (⟨98479,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1263_0_0v (by simp) n1263_0_0t0
private theorem n1263_0_0j1 : SpanFeatureComponent (atomOwner ⟨1263,by decide⟩) 113 (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) (⟨98479,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1263_0_0v (by simp) n1263_0_0t1
private theorem n1263_0_0j2 : SpanFeatureComponent (atomOwner ⟨1263,by decide⟩) 113 (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) (⟨98479,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1263_0_0v (by simp) n1263_0_0t2
private theorem n1263_0_0j3 : SpanFeatureComponent (atomOwner ⟨1263,by decide⟩) 113 (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) (⟨98479,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1263_0_0v (by simp) n1263_0_0t3
private theorem n1263_0_0j5 : SpanFeatureComponent (atomOwner ⟨1263,by decide⟩) 113 (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) (⟨98479,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1263_0_0v (by simp) n1263_0_0t5
private theorem n1263_0_0j6 : SpanFeatureComponent (atomOwner ⟨1263,by decide⟩) 113 (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) (⟨98479,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1263_0_0v (fun _ => activeSpan113) n1263_0_0t6
private theorem n1263_0_0j7 : SpanFeatureComponent (atomOwner ⟨1263,by decide⟩) 113 (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) (⟨98479,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1263_0_0v (by simp) n1263_0_0t7
private theorem n1263_0_0j8 : SpanFeatureComponent (atomOwner ⟨1263,by decide⟩) 113 (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) (⟨98479,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1263_0_0v (by simp) n1263_0_0t8
private theorem n1263_0_0j9 : SpanFeatureComponent (atomOwner ⟨1263,by decide⟩) 113 (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) (⟨98479,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1263_0_0v (by simp) n1263_0_0t9
private theorem n1263_0_0j10 : SpanFeatureComponent (atomOwner ⟨1263,by decide⟩) 113 (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) (⟨98479,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1263_0_0v (by simp) n1263_0_0t10
private theorem n1263_0_0j4 : SpanFeatureComponent (atomOwner ⟨1263,by decide⟩) 113 (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) (⟨98479,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1263_valid endpointValue1264_valid endpointPass1263_4
theorem atomReplay1263 : Numerics.SpanFeatureBounds (atomOwner ⟨1263,by decide⟩) (atomSpan ⟨1263,by decide⟩) (atomLeft ⟨1263,by decide⟩) (atomRight ⟨1263,by decide⟩) := by
  have hs : atomSpan ⟨1263,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1263,by decide⟩ = (⟨25815542849,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1263,by decide⟩ = (⟨98479,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1263_0_0j0
  · exact n1263_0_0j1
  · exact n1263_0_0j2
  · exact n1263_0_0j3
  · exact n1263_0_0j4
  · exact n1263_0_0j5
  · exact n1263_0_0j6
  · exact n1263_0_0j7
  · exact n1263_0_0j8
  · exact n1263_0_0j9
  · exact n1263_0_0j10
private theorem n1264_0_0j0 : SpanFeatureComponent (atomOwner ⟨1264,by decide⟩) 113 (⟨98479,172800,by decide,by decide⟩ : ℚ) (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1264_0_0v (by simp) n1264_0_0t0
private theorem n1264_0_0j1 : SpanFeatureComponent (atomOwner ⟨1264,by decide⟩) 113 (⟨98479,172800,by decide,by decide⟩ : ℚ) (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1264_0_0v (by simp) n1264_0_0t1
private theorem n1264_0_0j2 : SpanFeatureComponent (atomOwner ⟨1264,by decide⟩) 113 (⟨98479,172800,by decide,by decide⟩ : ℚ) (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1264_0_0v (by simp) n1264_0_0t2
private theorem n1264_0_0j3 : SpanFeatureComponent (atomOwner ⟨1264,by decide⟩) 113 (⟨98479,172800,by decide,by decide⟩ : ℚ) (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1264_0_0v (by simp) n1264_0_0t3
private theorem n1264_0_0j5 : SpanFeatureComponent (atomOwner ⟨1264,by decide⟩) 113 (⟨98479,172800,by decide,by decide⟩ : ℚ) (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1264_0_0v (by simp) n1264_0_0t5
private theorem n1264_0_0j6 : SpanFeatureComponent (atomOwner ⟨1264,by decide⟩) 113 (⟨98479,172800,by decide,by decide⟩ : ℚ) (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1264_0_0v (fun _ => activeSpan113) n1264_0_0t6
private theorem n1264_0_0j7 : SpanFeatureComponent (atomOwner ⟨1264,by decide⟩) 113 (⟨98479,172800,by decide,by decide⟩ : ℚ) (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1264_0_0v (by simp) n1264_0_0t7
private theorem n1264_0_0j8 : SpanFeatureComponent (atomOwner ⟨1264,by decide⟩) 113 (⟨98479,172800,by decide,by decide⟩ : ℚ) (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1264_0_0v (by simp) n1264_0_0t8
private theorem n1264_0_0j9 : SpanFeatureComponent (atomOwner ⟨1264,by decide⟩) 113 (⟨98479,172800,by decide,by decide⟩ : ℚ) (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1264_0_0v (by simp) n1264_0_0t9
private theorem n1264_0_0j10 : SpanFeatureComponent (atomOwner ⟨1264,by decide⟩) 113 (⟨98479,172800,by decide,by decide⟩ : ℚ) (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1264_0_0v (by simp) n1264_0_0t10
private theorem n1264_0_0j4 : SpanFeatureComponent (atomOwner ⟨1264,by decide⟩) 113 (⟨98479,172800,by decide,by decide⟩ : ℚ) (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1264_valid endpointValue1265_valid endpointPass1264_4
theorem atomReplay1264 : Numerics.SpanFeatureBounds (atomOwner ⟨1264,by decide⟩) (atomSpan ⟨1264,by decide⟩) (atomLeft ⟨1264,by decide⟩) (atomRight ⟨1264,by decide⟩) := by
  have hs : atomSpan ⟨1264,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1264,by decide⟩ = (⟨98479,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1264,by decide⟩ = (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1264_0_0j0
  · exact n1264_0_0j1
  · exact n1264_0_0j2
  · exact n1264_0_0j3
  · exact n1264_0_0j4
  · exact n1264_0_0j5
  · exact n1264_0_0j6
  · exact n1264_0_0j7
  · exact n1264_0_0j8
  · exact n1264_0_0j9
  · exact n1264_0_0j10
private theorem n1265_0_0j0 : SpanFeatureComponent (atomOwner ⟨1265,by decide⟩) 113 (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1265_0_0v (by simp) n1265_0_0t0
private theorem n1265_0_0j1 : SpanFeatureComponent (atomOwner ⟨1265,by decide⟩) 113 (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1265_0_0v (by simp) n1265_0_0t1
private theorem n1265_0_0j2 : SpanFeatureComponent (atomOwner ⟨1265,by decide⟩) 113 (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1265_0_0v (by simp) n1265_0_0t2
private theorem n1265_0_0j3 : SpanFeatureComponent (atomOwner ⟨1265,by decide⟩) 113 (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1265_0_0v (by simp) n1265_0_0t3
private theorem n1265_0_0j5 : SpanFeatureComponent (atomOwner ⟨1265,by decide⟩) 113 (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1265_0_0v (by simp) n1265_0_0t5
private theorem n1265_0_0j6 : SpanFeatureComponent (atomOwner ⟨1265,by decide⟩) 113 (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1265_0_0v (fun _ => activeSpan113) n1265_0_0t6
private theorem n1265_0_0j7 : SpanFeatureComponent (atomOwner ⟨1265,by decide⟩) 113 (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1265_0_0v (by simp) n1265_0_0t7
private theorem n1265_0_0j8 : SpanFeatureComponent (atomOwner ⟨1265,by decide⟩) 113 (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1265_0_0v (by simp) n1265_0_0t8
private theorem n1265_0_0j9 : SpanFeatureComponent (atomOwner ⟨1265,by decide⟩) 113 (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1265_0_0v (by simp) n1265_0_0t9
private theorem n1265_0_0j10 : SpanFeatureComponent (atomOwner ⟨1265,by decide⟩) 113 (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1265_0_0v (by simp) n1265_0_0t10
private theorem n1265_0_0j4 : SpanFeatureComponent (atomOwner ⟨1265,by decide⟩) 113 (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1265_valid endpointValue1266_valid endpointPass1265_4
theorem atomReplay1265 : Numerics.SpanFeatureBounds (atomOwner ⟨1265,by decide⟩) (atomSpan ⟨1265,by decide⟩) (atomLeft ⟨1265,by decide⟩) (atomRight ⟨1265,by decide⟩) := by
  have hs : atomSpan ⟨1265,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1265,by decide⟩ = (⟨956141229,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1265,by decide⟩ = (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1265_0_0j0
  · exact n1265_0_0j1
  · exact n1265_0_0j2
  · exact n1265_0_0j3
  · exact n1265_0_0j4
  · exact n1265_0_0j5
  · exact n1265_0_0j6
  · exact n1265_0_0j7
  · exact n1265_0_0j8
  · exact n1265_0_0j9
  · exact n1265_0_0j10
private theorem n1266_0_0j0 : SpanFeatureComponent (atomOwner ⟨1266,by decide⟩) 113 (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1266_0_0v (by simp) n1266_0_0t0
private theorem n1266_0_0j1 : SpanFeatureComponent (atomOwner ⟨1266,by decide⟩) 113 (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1266_0_0v (by simp) n1266_0_0t1
private theorem n1266_0_0j2 : SpanFeatureComponent (atomOwner ⟨1266,by decide⟩) 113 (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1266_0_0v (by simp) n1266_0_0t2
private theorem n1266_0_0j3 : SpanFeatureComponent (atomOwner ⟨1266,by decide⟩) 113 (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1266_0_0v (by simp) n1266_0_0t3
private theorem n1266_0_0j5 : SpanFeatureComponent (atomOwner ⟨1266,by decide⟩) 113 (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1266_0_0v (by simp) n1266_0_0t5
private theorem n1266_0_0j6 : SpanFeatureComponent (atomOwner ⟨1266,by decide⟩) 113 (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1266_0_0v (fun _ => activeSpan113) n1266_0_0t6
private theorem n1266_0_0j7 : SpanFeatureComponent (atomOwner ⟨1266,by decide⟩) 113 (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1266_0_0v (by simp) n1266_0_0t7
private theorem n1266_0_0j8 : SpanFeatureComponent (atomOwner ⟨1266,by decide⟩) 113 (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1266_0_0v (by simp) n1266_0_0t8
private theorem n1266_0_0j9 : SpanFeatureComponent (atomOwner ⟨1266,by decide⟩) 113 (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1266_0_0v (by simp) n1266_0_0t9
private theorem n1266_0_0j10 : SpanFeatureComponent (atomOwner ⟨1266,by decide⟩) 113 (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1266_0_0v (by simp) n1266_0_0t10
private theorem n1266_0_0j4 : SpanFeatureComponent (atomOwner ⟨1266,by decide⟩) 113 (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1266_valid endpointValue1267_valid endpointPass1266_4
theorem atomReplay1266 : Numerics.SpanFeatureBounds (atomOwner ⟨1266,by decide⟩) (atomSpan ⟨1266,by decide⟩) (atomLeft ⟨1266,by decide⟩) (atomRight ⟨1266,by decide⟩) := by
  have hs : atomSpan ⟨1266,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1266,by decide⟩ = (⟨3226993183,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1266,by decide⟩ = (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1266_0_0j0
  · exact n1266_0_0j1
  · exact n1266_0_0j2
  · exact n1266_0_0j3
  · exact n1266_0_0j4
  · exact n1266_0_0j5
  · exact n1266_0_0j6
  · exact n1266_0_0j7
  · exact n1266_0_0j8
  · exact n1266_0_0j9
  · exact n1266_0_0j10
private theorem n1267_0_0j0 : SpanFeatureComponent (atomOwner ⟨1267,by decide⟩) 113 (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) (⟨14939933,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1267_0_0v (by simp) n1267_0_0t0
private theorem n1267_0_0j1 : SpanFeatureComponent (atomOwner ⟨1267,by decide⟩) 113 (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) (⟨14939933,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1267_0_0v (by simp) n1267_0_0t1
private theorem n1267_0_0j2 : SpanFeatureComponent (atomOwner ⟨1267,by decide⟩) 113 (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) (⟨14939933,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1267_0_0v (by simp) n1267_0_0t2
private theorem n1267_0_0j3 : SpanFeatureComponent (atomOwner ⟨1267,by decide⟩) 113 (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) (⟨14939933,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1267_0_0v (by simp) n1267_0_0t3
private theorem n1267_0_0j5 : SpanFeatureComponent (atomOwner ⟨1267,by decide⟩) 113 (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) (⟨14939933,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1267_0_0v (by simp) n1267_0_0t5
private theorem n1267_0_0j6 : SpanFeatureComponent (atomOwner ⟨1267,by decide⟩) 113 (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) (⟨14939933,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1267_0_0v (fun _ => activeSpan113) n1267_0_0t6
private theorem n1267_0_0j7 : SpanFeatureComponent (atomOwner ⟨1267,by decide⟩) 113 (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) (⟨14939933,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1267_0_0v (by simp) n1267_0_0t7
private theorem n1267_0_0j8 : SpanFeatureComponent (atomOwner ⟨1267,by decide⟩) 113 (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) (⟨14939933,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1267_0_0v (by simp) n1267_0_0t8
private theorem n1267_0_0j9 : SpanFeatureComponent (atomOwner ⟨1267,by decide⟩) 113 (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) (⟨14939933,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1267_0_0v (by simp) n1267_0_0t9
private theorem n1267_0_0j10 : SpanFeatureComponent (atomOwner ⟨1267,by decide⟩) 113 (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) (⟨14939933,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1267_0_0v (by simp) n1267_0_0t10
private theorem n1267_0_0j4 : SpanFeatureComponent (atomOwner ⟨1267,by decide⟩) 113 (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) (⟨14939933,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1267_valid endpointValue1268_valid endpointPass1267_4
theorem atomReplay1267 : Numerics.SpanFeatureBounds (atomOwner ⟨1267,by decide⟩) (atomSpan ⟨1267,by decide⟩) (atomLeft ⟨1267,by decide⟩) (atomRight ⟨1267,by decide⟩) := by
  have hs : atomSpan ⟨1267,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1267,by decide⟩ = (⟨25816075813,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1267,by decide⟩ = (⟨14939933,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1267_0_0j0
  · exact n1267_0_0j1
  · exact n1267_0_0j2
  · exact n1267_0_0j3
  · exact n1267_0_0j4
  · exact n1267_0_0j5
  · exact n1267_0_0j6
  · exact n1267_0_0j7
  · exact n1267_0_0j8
  · exact n1267_0_0j9
  · exact n1267_0_0j10
private theorem n1268_0_0j0 : SpanFeatureComponent (atomOwner ⟨1268,by decide⟩) 113 (⟨14939933,26214400,by decide,by decide⟩ : ℚ) (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1268_0_0v (by simp) n1268_0_0t0
private theorem n1268_0_0j1 : SpanFeatureComponent (atomOwner ⟨1268,by decide⟩) 113 (⟨14939933,26214400,by decide,by decide⟩ : ℚ) (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1268_0_0v (by simp) n1268_0_0t1
private theorem n1268_0_0j2 : SpanFeatureComponent (atomOwner ⟨1268,by decide⟩) 113 (⟨14939933,26214400,by decide,by decide⟩ : ℚ) (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1268_0_0v (by simp) n1268_0_0t2
private theorem n1268_0_0j3 : SpanFeatureComponent (atomOwner ⟨1268,by decide⟩) 113 (⟨14939933,26214400,by decide,by decide⟩ : ℚ) (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1268_0_0v (by simp) n1268_0_0t3
private theorem n1268_0_0j5 : SpanFeatureComponent (atomOwner ⟨1268,by decide⟩) 113 (⟨14939933,26214400,by decide,by decide⟩ : ℚ) (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1268_0_0v (by simp) n1268_0_0t5
private theorem n1268_0_0j6 : SpanFeatureComponent (atomOwner ⟨1268,by decide⟩) 113 (⟨14939933,26214400,by decide,by decide⟩ : ℚ) (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1268_0_0v (fun _ => activeSpan113) n1268_0_0t6
private theorem n1268_0_0j7 : SpanFeatureComponent (atomOwner ⟨1268,by decide⟩) 113 (⟨14939933,26214400,by decide,by decide⟩ : ℚ) (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1268_0_0v (by simp) n1268_0_0t7
private theorem n1268_0_0j8 : SpanFeatureComponent (atomOwner ⟨1268,by decide⟩) 113 (⟨14939933,26214400,by decide,by decide⟩ : ℚ) (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1268_0_0v (by simp) n1268_0_0t8
private theorem n1268_0_0j9 : SpanFeatureComponent (atomOwner ⟨1268,by decide⟩) 113 (⟨14939933,26214400,by decide,by decide⟩ : ℚ) (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1268_0_0v (by simp) n1268_0_0t9
private theorem n1268_0_0j10 : SpanFeatureComponent (atomOwner ⟨1268,by decide⟩) 113 (⟨14939933,26214400,by decide,by decide⟩ : ℚ) (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1268_0_0v (by simp) n1268_0_0t10
private theorem n1268_0_0j4 : SpanFeatureComponent (atomOwner ⟨1268,by decide⟩) 113 (⟨14939933,26214400,by decide,by decide⟩ : ℚ) (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1268_valid endpointValue1269_valid endpointPass1268_4
theorem atomReplay1268 : Numerics.SpanFeatureBounds (atomOwner ⟨1268,by decide⟩) (atomSpan ⟨1268,by decide⟩) (atomLeft ⟨1268,by decide⟩) (atomRight ⟨1268,by decide⟩) := by
  have hs : atomSpan ⟨1268,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1268,by decide⟩ = (⟨14939933,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1268,by decide⟩ = (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1268_0_0j0
  · exact n1268_0_0j1
  · exact n1268_0_0j2
  · exact n1268_0_0j3
  · exact n1268_0_0j4
  · exact n1268_0_0j5
  · exact n1268_0_0j6
  · exact n1268_0_0j7
  · exact n1268_0_0j8
  · exact n1268_0_0j9
  · exact n1268_0_0j10
private theorem n1269_0_0j0 : SpanFeatureComponent (atomOwner ⟨1269,by decide⟩) 113 (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1269_0_0v (by simp) n1269_0_0t0
private theorem n1269_0_0j1 : SpanFeatureComponent (atomOwner ⟨1269,by decide⟩) 113 (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1269_0_0v (by simp) n1269_0_0t1
private theorem n1269_0_0j2 : SpanFeatureComponent (atomOwner ⟨1269,by decide⟩) 113 (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1269_0_0v (by simp) n1269_0_0t2
private theorem n1269_0_0j3 : SpanFeatureComponent (atomOwner ⟨1269,by decide⟩) 113 (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1269_0_0v (by simp) n1269_0_0t3
private theorem n1269_0_0j5 : SpanFeatureComponent (atomOwner ⟨1269,by decide⟩) 113 (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1269_0_0v (by simp) n1269_0_0t5
private theorem n1269_0_0j6 : SpanFeatureComponent (atomOwner ⟨1269,by decide⟩) 113 (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1269_0_0v (fun _ => activeSpan113) n1269_0_0t6
private theorem n1269_0_0j7 : SpanFeatureComponent (atomOwner ⟨1269,by decide⟩) 113 (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1269_0_0v (by simp) n1269_0_0t7
private theorem n1269_0_0j8 : SpanFeatureComponent (atomOwner ⟨1269,by decide⟩) 113 (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1269_0_0v (by simp) n1269_0_0t8
private theorem n1269_0_0j9 : SpanFeatureComponent (atomOwner ⟨1269,by decide⟩) 113 (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1269_0_0v (by simp) n1269_0_0t9
private theorem n1269_0_0j10 : SpanFeatureComponent (atomOwner ⟨1269,by decide⟩) 113 (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1269_0_0v (by simp) n1269_0_0t10
private theorem n1269_0_0j4 : SpanFeatureComponent (atomOwner ⟨1269,by decide⟩) 113 (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1269_valid endpointValue1270_valid endpointPass1269_4
theorem atomReplay1269 : Numerics.SpanFeatureBounds (atomOwner ⟨1269,by decide⟩) (atomSpan ⟨1269,by decide⟩) (atomLeft ⟨1269,by decide⟩) (atomRight ⟨1269,by decide⟩) := by
  have hs : atomSpan ⟨1269,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1269,by decide⟩ = (⟨25816330691,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1269,by decide⟩ = (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1269_0_0j0
  · exact n1269_0_0j1
  · exact n1269_0_0j2
  · exact n1269_0_0j3
  · exact n1269_0_0j4
  · exact n1269_0_0j5
  · exact n1269_0_0j6
  · exact n1269_0_0j7
  · exact n1269_0_0j8
  · exact n1269_0_0j9
  · exact n1269_0_0j10
private theorem n1270_0_0j0 : SpanFeatureComponent (atomOwner ⟨1270,by decide⟩) 113 (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1270_0_0v (by simp) n1270_0_0t0
private theorem n1270_0_0j1 : SpanFeatureComponent (atomOwner ⟨1270,by decide⟩) 113 (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1270_0_0v (by simp) n1270_0_0t1
private theorem n1270_0_0j2 : SpanFeatureComponent (atomOwner ⟨1270,by decide⟩) 113 (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1270_0_0v (by simp) n1270_0_0t2
private theorem n1270_0_0j3 : SpanFeatureComponent (atomOwner ⟨1270,by decide⟩) 113 (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1270_0_0v (by simp) n1270_0_0t3
private theorem n1270_0_0j5 : SpanFeatureComponent (atomOwner ⟨1270,by decide⟩) 113 (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1270_0_0v (by simp) n1270_0_0t5
private theorem n1270_0_0j6 : SpanFeatureComponent (atomOwner ⟨1270,by decide⟩) 113 (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1270_0_0v (fun _ => activeSpan113) n1270_0_0t6
private theorem n1270_0_0j7 : SpanFeatureComponent (atomOwner ⟨1270,by decide⟩) 113 (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1270_0_0v (by simp) n1270_0_0t7
private theorem n1270_0_0j8 : SpanFeatureComponent (atomOwner ⟨1270,by decide⟩) 113 (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1270_0_0v (by simp) n1270_0_0t8
private theorem n1270_0_0j9 : SpanFeatureComponent (atomOwner ⟨1270,by decide⟩) 113 (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1270_0_0v (by simp) n1270_0_0t9
private theorem n1270_0_0j10 : SpanFeatureComponent (atomOwner ⟨1270,by decide⟩) 113 (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1270_0_0v (by simp) n1270_0_0t10
private theorem n1270_0_0j4 : SpanFeatureComponent (atomOwner ⟨1270,by decide⟩) 113 (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1270_valid endpointValue1271_valid endpointPass1270_4
theorem atomReplay1270 : Numerics.SpanFeatureBounds (atomOwner ⟨1270,by decide⟩) (atomSpan ⟨1270,by decide⟩) (atomLeft ⟨1270,by decide⟩) (atomRight ⟨1270,by decide⟩) := by
  have hs : atomSpan ⟨1270,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1270,by decide⟩ = (⟨3227056901,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1270,by decide⟩ = (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1270_0_0j0
  · exact n1270_0_0j1
  · exact n1270_0_0j2
  · exact n1270_0_0j3
  · exact n1270_0_0j4
  · exact n1270_0_0j5
  · exact n1270_0_0j6
  · exact n1270_0_0j7
  · exact n1270_0_0j8
  · exact n1270_0_0j9
  · exact n1270_0_0j10
private theorem n1271_0_0j0 : SpanFeatureComponent (atomOwner ⟨1271,by decide⟩) 113 (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) (⟨50423239,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1271_0_0v (by simp) n1271_0_0t0
private theorem n1271_0_0j1 : SpanFeatureComponent (atomOwner ⟨1271,by decide⟩) 113 (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) (⟨50423239,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1271_0_0v (by simp) n1271_0_0t1
private theorem n1271_0_0j2 : SpanFeatureComponent (atomOwner ⟨1271,by decide⟩) 113 (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) (⟨50423239,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1271_0_0v (by simp) n1271_0_0t2
private theorem n1271_0_0j3 : SpanFeatureComponent (atomOwner ⟨1271,by decide⟩) 113 (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) (⟨50423239,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1271_0_0v (by simp) n1271_0_0t3
private theorem n1271_0_0j5 : SpanFeatureComponent (atomOwner ⟨1271,by decide⟩) 113 (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) (⟨50423239,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1271_0_0v (by simp) n1271_0_0t5
private theorem n1271_0_0j6 : SpanFeatureComponent (atomOwner ⟨1271,by decide⟩) 113 (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) (⟨50423239,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1271_0_0v (fun _ => activeSpan113) n1271_0_0t6
private theorem n1271_0_0j7 : SpanFeatureComponent (atomOwner ⟨1271,by decide⟩) 113 (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) (⟨50423239,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1271_0_0v (by simp) n1271_0_0t7
private theorem n1271_0_0j8 : SpanFeatureComponent (atomOwner ⟨1271,by decide⟩) 113 (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) (⟨50423239,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1271_0_0v (by simp) n1271_0_0t8
private theorem n1271_0_0j9 : SpanFeatureComponent (atomOwner ⟨1271,by decide⟩) 113 (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) (⟨50423239,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1271_0_0v (by simp) n1271_0_0t9
private theorem n1271_0_0j10 : SpanFeatureComponent (atomOwner ⟨1271,by decide⟩) 113 (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) (⟨50423239,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1271_0_0v (by simp) n1271_0_0t10
private theorem n1271_0_0j4 : SpanFeatureComponent (atomOwner ⟨1271,by decide⟩) 113 (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) (⟨50423239,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1271_valid endpointValue1272_valid endpointPass1271_4
theorem atomReplay1271 : Numerics.SpanFeatureBounds (atomOwner ⟨1271,by decide⟩) (atomSpan ⟨1271,by decide⟩) (atomLeft ⟨1271,by decide⟩) (atomRight ⟨1271,by decide⟩) := by
  have hs : atomSpan ⟨1271,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1271,by decide⟩ = (⟨956169547,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1271,by decide⟩ = (⟨50423239,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1271_0_0j0
  · exact n1271_0_0j1
  · exact n1271_0_0j2
  · exact n1271_0_0j3
  · exact n1271_0_0j4
  · exact n1271_0_0j5
  · exact n1271_0_0j6
  · exact n1271_0_0j7
  · exact n1271_0_0j8
  · exact n1271_0_0j9
  · exact n1271_0_0j10
private theorem n1272_0_0j0 : SpanFeatureComponent (atomOwner ⟨1272,by decide⟩) 113 (⟨50423239,88473600,by decide,by decide⟩ : ℚ) (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1272_0_0v (by simp) n1272_0_0t0
private theorem n1272_0_0j1 : SpanFeatureComponent (atomOwner ⟨1272,by decide⟩) 113 (⟨50423239,88473600,by decide,by decide⟩ : ℚ) (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1272_0_0v (by simp) n1272_0_0t1
private theorem n1272_0_0j2 : SpanFeatureComponent (atomOwner ⟨1272,by decide⟩) 113 (⟨50423239,88473600,by decide,by decide⟩ : ℚ) (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1272_0_0v (by simp) n1272_0_0t2
private theorem n1272_0_0j3 : SpanFeatureComponent (atomOwner ⟨1272,by decide⟩) 113 (⟨50423239,88473600,by decide,by decide⟩ : ℚ) (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1272_0_0v (by simp) n1272_0_0t3
private theorem n1272_0_0j5 : SpanFeatureComponent (atomOwner ⟨1272,by decide⟩) 113 (⟨50423239,88473600,by decide,by decide⟩ : ℚ) (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1272_0_0v (by simp) n1272_0_0t5
private theorem n1272_0_0j6 : SpanFeatureComponent (atomOwner ⟨1272,by decide⟩) 113 (⟨50423239,88473600,by decide,by decide⟩ : ℚ) (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1272_0_0v (fun _ => activeSpan113) n1272_0_0t6
private theorem n1272_0_0j7 : SpanFeatureComponent (atomOwner ⟨1272,by decide⟩) 113 (⟨50423239,88473600,by decide,by decide⟩ : ℚ) (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1272_0_0v (by simp) n1272_0_0t7
private theorem n1272_0_0j8 : SpanFeatureComponent (atomOwner ⟨1272,by decide⟩) 113 (⟨50423239,88473600,by decide,by decide⟩ : ℚ) (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1272_0_0v (by simp) n1272_0_0t8
private theorem n1272_0_0j9 : SpanFeatureComponent (atomOwner ⟨1272,by decide⟩) 113 (⟨50423239,88473600,by decide,by decide⟩ : ℚ) (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1272_0_0v (by simp) n1272_0_0t9
private theorem n1272_0_0j10 : SpanFeatureComponent (atomOwner ⟨1272,by decide⟩) 113 (⟨50423239,88473600,by decide,by decide⟩ : ℚ) (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1272_0_0v (by simp) n1272_0_0t10
private theorem n1272_0_0j4 : SpanFeatureComponent (atomOwner ⟨1272,by decide⟩) 113 (⟨50423239,88473600,by decide,by decide⟩ : ℚ) (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1272_valid endpointValue1273_valid endpointPass1272_4
theorem atomReplay1272 : Numerics.SpanFeatureBounds (atomOwner ⟨1272,by decide⟩) (atomSpan ⟨1272,by decide⟩) (atomLeft ⟨1272,by decide⟩) (atomRight ⟨1272,by decide⟩) := by
  have hs : atomSpan ⟨1272,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1272,by decide⟩ = (⟨50423239,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1272,by decide⟩ = (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1272_0_0j0
  · exact n1272_0_0j1
  · exact n1272_0_0j2
  · exact n1272_0_0j3
  · exact n1272_0_0j4
  · exact n1272_0_0j5
  · exact n1272_0_0j6
  · exact n1272_0_0j7
  · exact n1272_0_0j8
  · exact n1272_0_0j9
  · exact n1272_0_0j10
private theorem n1273_0_0j0 : SpanFeatureComponent (atomOwner ⟨1273,by decide⟩) 113 (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) (⟨119522841,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1273_0_0v (by simp) n1273_0_0t0
private theorem n1273_0_0j1 : SpanFeatureComponent (atomOwner ⟨1273,by decide⟩) 113 (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) (⟨119522841,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1273_0_0v (by simp) n1273_0_0t1
private theorem n1273_0_0j2 : SpanFeatureComponent (atomOwner ⟨1273,by decide⟩) 113 (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) (⟨119522841,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1273_0_0v (by simp) n1273_0_0t2
private theorem n1273_0_0j3 : SpanFeatureComponent (atomOwner ⟨1273,by decide⟩) 113 (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) (⟨119522841,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1273_0_0v (by simp) n1273_0_0t3
private theorem n1273_0_0j5 : SpanFeatureComponent (atomOwner ⟨1273,by decide⟩) 113 (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) (⟨119522841,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1273_0_0v (by simp) n1273_0_0t5
private theorem n1273_0_0j6 : SpanFeatureComponent (atomOwner ⟨1273,by decide⟩) 113 (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) (⟨119522841,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1273_0_0v (fun _ => activeSpan113) n1273_0_0t6
private theorem n1273_0_0j7 : SpanFeatureComponent (atomOwner ⟨1273,by decide⟩) 113 (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) (⟨119522841,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1273_0_0v (by simp) n1273_0_0t7
private theorem n1273_0_0j8 : SpanFeatureComponent (atomOwner ⟨1273,by decide⟩) 113 (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) (⟨119522841,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1273_0_0v (by simp) n1273_0_0t8
private theorem n1273_0_0j9 : SpanFeatureComponent (atomOwner ⟨1273,by decide⟩) 113 (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) (⟨119522841,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1273_0_0v (by simp) n1273_0_0t9
private theorem n1273_0_0j10 : SpanFeatureComponent (atomOwner ⟨1273,by decide⟩) 113 (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) (⟨119522841,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1273_0_0v (by simp) n1273_0_0t10
private theorem n1273_0_0j4 : SpanFeatureComponent (atomOwner ⟨1273,by decide⟩) 113 (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) (⟨119522841,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1273_valid endpointValue1274_valid endpointPass1273_4
theorem atomReplay1273 : Numerics.SpanFeatureBounds (atomOwner ⟨1273,by decide⟩) (atomSpan ⟨1273,by decide⟩) (atomLeft ⟨1273,by decide⟩) (atomRight ⟨1273,by decide⟩) := by
  have hs : atomSpan ⟨1273,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1273,by decide⟩ = (⟨25816816999,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1273,by decide⟩ = (⟨119522841,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1273_0_0j0
  · exact n1273_0_0j1
  · exact n1273_0_0j2
  · exact n1273_0_0j3
  · exact n1273_0_0j4
  · exact n1273_0_0j5
  · exact n1273_0_0j6
  · exact n1273_0_0j7
  · exact n1273_0_0j8
  · exact n1273_0_0j9
  · exact n1273_0_0j10
private theorem n1274_0_0j0 : SpanFeatureComponent (atomOwner ⟨1274,by decide⟩) 113 (⟨119522841,209715200,by decide,by decide⟩ : ℚ) (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1274_0_0v (by simp) n1274_0_0t0
private theorem n1274_0_0j1 : SpanFeatureComponent (atomOwner ⟨1274,by decide⟩) 113 (⟨119522841,209715200,by decide,by decide⟩ : ℚ) (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1274_0_0v (by simp) n1274_0_0t1
private theorem n1274_0_0j2 : SpanFeatureComponent (atomOwner ⟨1274,by decide⟩) 113 (⟨119522841,209715200,by decide,by decide⟩ : ℚ) (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1274_0_0v (by simp) n1274_0_0t2
private theorem n1274_0_0j3 : SpanFeatureComponent (atomOwner ⟨1274,by decide⟩) 113 (⟨119522841,209715200,by decide,by decide⟩ : ℚ) (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1274_0_0v (by simp) n1274_0_0t3
private theorem n1274_0_0j5 : SpanFeatureComponent (atomOwner ⟨1274,by decide⟩) 113 (⟨119522841,209715200,by decide,by decide⟩ : ℚ) (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1274_0_0v (by simp) n1274_0_0t5
private theorem n1274_0_0j6 : SpanFeatureComponent (atomOwner ⟨1274,by decide⟩) 113 (⟨119522841,209715200,by decide,by decide⟩ : ℚ) (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1274_0_0v (fun _ => activeSpan113) n1274_0_0t6
private theorem n1274_0_0j7 : SpanFeatureComponent (atomOwner ⟨1274,by decide⟩) 113 (⟨119522841,209715200,by decide,by decide⟩ : ℚ) (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1274_0_0v (by simp) n1274_0_0t7
private theorem n1274_0_0j8 : SpanFeatureComponent (atomOwner ⟨1274,by decide⟩) 113 (⟨119522841,209715200,by decide,by decide⟩ : ℚ) (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1274_0_0v (by simp) n1274_0_0t8
private theorem n1274_0_0j9 : SpanFeatureComponent (atomOwner ⟨1274,by decide⟩) 113 (⟨119522841,209715200,by decide,by decide⟩ : ℚ) (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1274_0_0v (by simp) n1274_0_0t9
private theorem n1274_0_0j10 : SpanFeatureComponent (atomOwner ⟨1274,by decide⟩) 113 (⟨119522841,209715200,by decide,by decide⟩ : ℚ) (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1274_0_0v (by simp) n1274_0_0t10
private theorem n1274_0_0j4 : SpanFeatureComponent (atomOwner ⟨1274,by decide⟩) 113 (⟨119522841,209715200,by decide,by decide⟩ : ℚ) (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1274_valid endpointValue1275_valid endpointPass1274_4
theorem atomReplay1274 : Numerics.SpanFeatureBounds (atomOwner ⟨1274,by decide⟩) (atomSpan ⟨1274,by decide⟩) (atomLeft ⟨1274,by decide⟩) (atomRight ⟨1274,by decide⟩) := by
  have hs : atomSpan ⟨1274,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1274,by decide⟩ = (⟨119522841,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1274,by decide⟩ = (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1274_0_0j0
  · exact n1274_0_0j1
  · exact n1274_0_0j2
  · exact n1274_0_0j3
  · exact n1274_0_0j4
  · exact n1274_0_0j5
  · exact n1274_0_0j6
  · exact n1274_0_0j7
  · exact n1274_0_0j8
  · exact n1274_0_0j9
  · exact n1274_0_0j10
private theorem n1275_0_0j0 : SpanFeatureComponent (atomOwner ⟨1275,by decide⟩) 113 (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) (⟨403393141,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1275_0_0v (by simp) n1275_0_0t0
private theorem n1275_0_0j1 : SpanFeatureComponent (atomOwner ⟨1275,by decide⟩) 113 (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) (⟨403393141,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1275_0_0v (by simp) n1275_0_0t1
private theorem n1275_0_0j2 : SpanFeatureComponent (atomOwner ⟨1275,by decide⟩) 113 (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) (⟨403393141,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1275_0_0v (by simp) n1275_0_0t2
private theorem n1275_0_0j3 : SpanFeatureComponent (atomOwner ⟨1275,by decide⟩) 113 (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) (⟨403393141,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1275_0_0v (by simp) n1275_0_0t3
private theorem n1275_0_0j5 : SpanFeatureComponent (atomOwner ⟨1275,by decide⟩) 113 (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) (⟨403393141,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1275_0_0v (by simp) n1275_0_0t5
private theorem n1275_0_0j6 : SpanFeatureComponent (atomOwner ⟨1275,by decide⟩) 113 (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) (⟨403393141,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1275_0_0v (fun _ => activeSpan113) n1275_0_0t6
private theorem n1275_0_0j7 : SpanFeatureComponent (atomOwner ⟨1275,by decide⟩) 113 (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) (⟨403393141,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1275_0_0v (by simp) n1275_0_0t7
private theorem n1275_0_0j8 : SpanFeatureComponent (atomOwner ⟨1275,by decide⟩) 113 (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) (⟨403393141,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1275_0_0v (by simp) n1275_0_0t8
private theorem n1275_0_0j9 : SpanFeatureComponent (atomOwner ⟨1275,by decide⟩) 113 (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) (⟨403393141,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1275_0_0v (by simp) n1275_0_0t9
private theorem n1275_0_0j10 : SpanFeatureComponent (atomOwner ⟨1275,by decide⟩) 113 (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) (⟨403393141,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1275_0_0v (by simp) n1275_0_0t10
private theorem n1275_0_0j4 : SpanFeatureComponent (atomOwner ⟨1275,by decide⟩) 113 (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) (⟨403393141,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1275_valid endpointValue1276_valid endpointPass1275_4
theorem atomReplay1275 : Numerics.SpanFeatureBounds (atomOwner ⟨1275,by decide⟩) (atomSpan ⟨1275,by decide⟩) (atomLeft ⟨1275,by decide⟩) (atomRight ⟨1275,by decide⟩) := by
  have hs : atomSpan ⟨1275,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1275,by decide⟩ = (⟨25817048333,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1275,by decide⟩ = (⟨403393141,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1275_0_0j0
  · exact n1275_0_0j1
  · exact n1275_0_0j2
  · exact n1275_0_0j3
  · exact n1275_0_0j4
  · exact n1275_0_0j5
  · exact n1275_0_0j6
  · exact n1275_0_0j7
  · exact n1275_0_0j8
  · exact n1275_0_0j9
  · exact n1275_0_0j10
private theorem n1276_0_0j0 : SpanFeatureComponent (atomOwner ⟨1276,by decide⟩) 113 (⟨403393141,707788800,by decide,by decide⟩ : ℚ) (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1276_0_0v (by simp) n1276_0_0t0
private theorem n1276_0_0j1 : SpanFeatureComponent (atomOwner ⟨1276,by decide⟩) 113 (⟨403393141,707788800,by decide,by decide⟩ : ℚ) (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1276_0_0v (by simp) n1276_0_0t1
private theorem n1276_0_0j2 : SpanFeatureComponent (atomOwner ⟨1276,by decide⟩) 113 (⟨403393141,707788800,by decide,by decide⟩ : ℚ) (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1276_0_0v (by simp) n1276_0_0t2
private theorem n1276_0_0j3 : SpanFeatureComponent (atomOwner ⟨1276,by decide⟩) 113 (⟨403393141,707788800,by decide,by decide⟩ : ℚ) (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1276_0_0v (by simp) n1276_0_0t3
private theorem n1276_0_0j5 : SpanFeatureComponent (atomOwner ⟨1276,by decide⟩) 113 (⟨403393141,707788800,by decide,by decide⟩ : ℚ) (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1276_0_0v (by simp) n1276_0_0t5
private theorem n1276_0_0j6 : SpanFeatureComponent (atomOwner ⟨1276,by decide⟩) 113 (⟨403393141,707788800,by decide,by decide⟩ : ℚ) (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1276_0_0v (fun _ => activeSpan113) n1276_0_0t6
private theorem n1276_0_0j7 : SpanFeatureComponent (atomOwner ⟨1276,by decide⟩) 113 (⟨403393141,707788800,by decide,by decide⟩ : ℚ) (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1276_0_0v (by simp) n1276_0_0t7
private theorem n1276_0_0j8 : SpanFeatureComponent (atomOwner ⟨1276,by decide⟩) 113 (⟨403393141,707788800,by decide,by decide⟩ : ℚ) (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1276_0_0v (by simp) n1276_0_0t8
private theorem n1276_0_0j9 : SpanFeatureComponent (atomOwner ⟨1276,by decide⟩) 113 (⟨403393141,707788800,by decide,by decide⟩ : ℚ) (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1276_0_0v (by simp) n1276_0_0t9
private theorem n1276_0_0j10 : SpanFeatureComponent (atomOwner ⟨1276,by decide⟩) 113 (⟨403393141,707788800,by decide,by decide⟩ : ℚ) (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1276_0_0v (by simp) n1276_0_0t10
private theorem n1276_0_0j4 : SpanFeatureComponent (atomOwner ⟨1276,by decide⟩) 113 (⟨403393141,707788800,by decide,by decide⟩ : ℚ) (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1276_valid endpointValue1277_valid endpointPass1276_4
theorem atomReplay1276 : Numerics.SpanFeatureBounds (atomOwner ⟨1276,by decide⟩) (atomSpan ⟨1276,by decide⟩) (atomLeft ⟨1276,by decide⟩) (atomRight ⟨1276,by decide⟩) := by
  have hs : atomSpan ⟨1276,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1276,by decide⟩ = (⟨403393141,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1276,by decide⟩ = (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1276_0_0j0
  · exact n1276_0_0j1
  · exact n1276_0_0j2
  · exact n1276_0_0j3
  · exact n1276_0_0j4
  · exact n1276_0_0j5
  · exact n1276_0_0j6
  · exact n1276_0_0j7
  · exact n1276_0_0j8
  · exact n1276_0_0j9
  · exact n1276_0_0j10
private theorem n1277_0_0j0 : SpanFeatureComponent (atomOwner ⟨1277,by decide⟩) 113 (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1277_0_0v (by simp) n1277_0_0t0
private theorem n1277_0_0j1 : SpanFeatureComponent (atomOwner ⟨1277,by decide⟩) 113 (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1277_0_0v (by simp) n1277_0_0t1
private theorem n1277_0_0j2 : SpanFeatureComponent (atomOwner ⟨1277,by decide⟩) 113 (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1277_0_0v (by simp) n1277_0_0t2
private theorem n1277_0_0j3 : SpanFeatureComponent (atomOwner ⟨1277,by decide⟩) 113 (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1277_0_0v (by simp) n1277_0_0t3
private theorem n1277_0_0j5 : SpanFeatureComponent (atomOwner ⟨1277,by decide⟩) 113 (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1277_0_0v (by simp) n1277_0_0t5
private theorem n1277_0_0j6 : SpanFeatureComponent (atomOwner ⟨1277,by decide⟩) 113 (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1277_0_0v (fun _ => activeSpan113) n1277_0_0t6
private theorem n1277_0_0j7 : SpanFeatureComponent (atomOwner ⟨1277,by decide⟩) 113 (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1277_0_0v (by simp) n1277_0_0t7
private theorem n1277_0_0j8 : SpanFeatureComponent (atomOwner ⟨1277,by decide⟩) 113 (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1277_0_0v (by simp) n1277_0_0t8
private theorem n1277_0_0j9 : SpanFeatureComponent (atomOwner ⟨1277,by decide⟩) 113 (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1277_0_0v (by simp) n1277_0_0t9
private theorem n1277_0_0j10 : SpanFeatureComponent (atomOwner ⟨1277,by decide⟩) 113 (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1277_0_0v (by simp) n1277_0_0t10
private theorem n1277_0_0j4 : SpanFeatureComponent (atomOwner ⟨1277,by decide⟩) 113 (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1277_valid endpointValue1278_valid endpointPass1277_4
theorem atomReplay1277 : Numerics.SpanFeatureBounds (atomOwner ⟨1277,by decide⟩) (atomSpan ⟨1277,by decide⟩) (atomLeft ⟨1277,by decide⟩) (atomRight ⟨1277,by decide⟩) := by
  have hs : atomSpan ⟨1277,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1277,by decide⟩ = (⟨956195249,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1277,by decide⟩ = (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1277_0_0j0
  · exact n1277_0_0j1
  · exact n1277_0_0j2
  · exact n1277_0_0j3
  · exact n1277_0_0j4
  · exact n1277_0_0j5
  · exact n1277_0_0j6
  · exact n1277_0_0j7
  · exact n1277_0_0j8
  · exact n1277_0_0j9
  · exact n1277_0_0j10
private theorem n1278_0_0j0 : SpanFeatureComponent (atomOwner ⟨1278,by decide⟩) 113 (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1278_0_0v (by simp) n1278_0_0t0
private theorem n1278_0_0j1 : SpanFeatureComponent (atomOwner ⟨1278,by decide⟩) 113 (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1278_0_0v (by simp) n1278_0_0t1
private theorem n1278_0_0j2 : SpanFeatureComponent (atomOwner ⟨1278,by decide⟩) 113 (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1278_0_0v (by simp) n1278_0_0t2
private theorem n1278_0_0j3 : SpanFeatureComponent (atomOwner ⟨1278,by decide⟩) 113 (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1278_0_0v (by simp) n1278_0_0t3
private theorem n1278_0_0j5 : SpanFeatureComponent (atomOwner ⟨1278,by decide⟩) 113 (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1278_0_0v (by simp) n1278_0_0t5
private theorem n1278_0_0j6 : SpanFeatureComponent (atomOwner ⟨1278,by decide⟩) 113 (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1278_0_0v (fun _ => activeSpan113) n1278_0_0t6
private theorem n1278_0_0j7 : SpanFeatureComponent (atomOwner ⟨1278,by decide⟩) 113 (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1278_0_0v (by simp) n1278_0_0t7
private theorem n1278_0_0j8 : SpanFeatureComponent (atomOwner ⟨1278,by decide⟩) 113 (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1278_0_0v (by simp) n1278_0_0t8
private theorem n1278_0_0j9 : SpanFeatureComponent (atomOwner ⟨1278,by decide⟩) 113 (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1278_0_0v (by simp) n1278_0_0t9
private theorem n1278_0_0j10 : SpanFeatureComponent (atomOwner ⟨1278,by decide⟩) 113 (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1278_0_0v (by simp) n1278_0_0t10
private theorem n1278_0_0j4 : SpanFeatureComponent (atomOwner ⟨1278,by decide⟩) 113 (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1278_valid endpointValue1279_valid endpointPass1278_4
theorem atomReplay1278 : Numerics.SpanFeatureBounds (atomOwner ⟨1278,by decide⟩) (atomSpan ⟨1278,by decide⟩) (atomLeft ⟨1278,by decide⟩) (atomRight ⟨1278,by decide⟩) := by
  have hs : atomSpan ⟨1278,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1278,by decide⟩ = (⟨3227172553,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1278,by decide⟩ = (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1278_0_0j0
  · exact n1278_0_0j1
  · exact n1278_0_0j2
  · exact n1278_0_0j3
  · exact n1278_0_0j4
  · exact n1278_0_0j5
  · exact n1278_0_0j6
  · exact n1278_0_0j7
  · exact n1278_0_0j8
  · exact n1278_0_0j9
  · exact n1278_0_0j10
private theorem n1279_0_0j0 : SpanFeatureComponent (atomOwner ⟨1279,by decide⟩) 113 (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) (⟨233449,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1279_0_0v (by simp) n1279_0_0t0
private theorem n1279_0_0j1 : SpanFeatureComponent (atomOwner ⟨1279,by decide⟩) 113 (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) (⟨233449,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1279_0_0v (by simp) n1279_0_0t1
private theorem n1279_0_0j2 : SpanFeatureComponent (atomOwner ⟨1279,by decide⟩) 113 (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) (⟨233449,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1279_0_0v (by simp) n1279_0_0t2
private theorem n1279_0_0j3 : SpanFeatureComponent (atomOwner ⟨1279,by decide⟩) 113 (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) (⟨233449,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1279_0_0v (by simp) n1279_0_0t3
private theorem n1279_0_0j5 : SpanFeatureComponent (atomOwner ⟨1279,by decide⟩) 113 (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) (⟨233449,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1279_0_0v (by simp) n1279_0_0t5
private theorem n1279_0_0j6 : SpanFeatureComponent (atomOwner ⟨1279,by decide⟩) 113 (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) (⟨233449,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1279_0_0v (fun _ => activeSpan113) n1279_0_0t6
private theorem n1279_0_0j7 : SpanFeatureComponent (atomOwner ⟨1279,by decide⟩) 113 (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) (⟨233449,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1279_0_0v (by simp) n1279_0_0t7
private theorem n1279_0_0j8 : SpanFeatureComponent (atomOwner ⟨1279,by decide⟩) 113 (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) (⟨233449,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1279_0_0v (by simp) n1279_0_0t8
private theorem n1279_0_0j9 : SpanFeatureComponent (atomOwner ⟨1279,by decide⟩) 113 (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) (⟨233449,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1279_0_0v (by simp) n1279_0_0t9
private theorem n1279_0_0j10 : SpanFeatureComponent (atomOwner ⟨1279,by decide⟩) 113 (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) (⟨233449,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1279_0_0v (by simp) n1279_0_0t10
private theorem n1279_0_0j4 : SpanFeatureComponent (atomOwner ⟨1279,by decide⟩) 113 (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) (⟨233449,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1279_valid endpointValue1280_valid endpointPass1279_4
theorem atomReplay1279 : Numerics.SpanFeatureBounds (atomOwner ⟨1279,by decide⟩) (atomSpan ⟨1279,by decide⟩) (atomLeft ⟨1279,by decide⟩) (atomRight ⟨1279,by decide⟩) := by
  have hs : atomSpan ⟨1279,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1279,by decide⟩ = (⟨25817487121,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1279,by decide⟩ = (⟨233449,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1279_0_0j0
  · exact n1279_0_0j1
  · exact n1279_0_0j2
  · exact n1279_0_0j3
  · exact n1279_0_0j4
  · exact n1279_0_0j5
  · exact n1279_0_0j6
  · exact n1279_0_0j7
  · exact n1279_0_0j8
  · exact n1279_0_0j9
  · exact n1279_0_0j10

theorem replayPart39 : CoversIndices AtomReplayed 1248 1280 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1248 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1248
  · intro h
    exact atomReplay1249
  · intro h
    exact atomReplay1250
  · intro h
    exact atomReplay1251
  · intro h
    exact atomReplay1252
  · intro h
    exact atomReplay1253
  · intro h
    exact atomReplay1254
  · intro h
    exact atomReplay1255
  · intro h
    exact atomReplay1256
  · intro h
    exact atomReplay1257
  · intro h
    exact atomReplay1258
  · intro h
    exact atomReplay1259
  · intro h
    exact atomReplay1260
  · intro h
    exact atomReplay1261
  · intro h
    exact atomReplay1262
  · intro h
    exact atomReplay1263
  · intro h
    exact atomReplay1264
  · intro h
    exact atomReplay1265
  · intro h
    exact atomReplay1266
  · intro h
    exact atomReplay1267
  · intro h
    exact atomReplay1268
  · intro h
    exact atomReplay1269
  · intro h
    exact atomReplay1270
  · intro h
    exact atomReplay1271
  · intro h
    exact atomReplay1272
  · intro h
    exact atomReplay1273
  · intro h
    exact atomReplay1274
  · intro h
    exact atomReplay1275
  · intro h
    exact atomReplay1276
  · intro h
    exact atomReplay1277
  · intro h
    exact atomReplay1278
  · intro h
    exact atomReplay1279
end Frankl.CertificateFeature
