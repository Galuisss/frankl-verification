import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part275
import Frankl.CertificateFeatureReplay.Part273
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8800_0_0j0 : SpanFeatureComponent (atomOwner ⟨8800,by decide⟩) 134 (⟨225354771,335544320,by decide,by decide⟩ : ℚ) (⟨475364231,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8800_0_0v (by simp) n8800_0_0t0
private theorem n8800_0_0j1 : SpanFeatureComponent (atomOwner ⟨8800,by decide⟩) 134 (⟨225354771,335544320,by decide,by decide⟩ : ℚ) (⟨475364231,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8800_0_0v (by simp) n8800_0_0t1
private theorem n8800_0_0j2 : SpanFeatureComponent (atomOwner ⟨8800,by decide⟩) 134 (⟨225354771,335544320,by decide,by decide⟩ : ℚ) (⟨475364231,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8800_0_0v (by simp) n8800_0_0t2
private theorem n8800_0_0j3 : SpanFeatureComponent (atomOwner ⟨8800,by decide⟩) 134 (⟨225354771,335544320,by decide,by decide⟩ : ℚ) (⟨475364231,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8800_0_0v (by simp) n8800_0_0t3
private theorem n8800_0_0j5 : SpanFeatureComponent (atomOwner ⟨8800,by decide⟩) 134 (⟨225354771,335544320,by decide,by decide⟩ : ℚ) (⟨475364231,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8800_0_0v (by simp) n8800_0_0t5
private theorem n8800_0_0j6 : SpanFeatureComponent (atomOwner ⟨8800,by decide⟩) 134 (⟨225354771,335544320,by decide,by decide⟩ : ℚ) (⟨475364231,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8800_0_0v (fun _ => activeSpan134) n8800_0_0t6
private theorem n8800_0_0j7 : SpanFeatureComponent (atomOwner ⟨8800,by decide⟩) 134 (⟨225354771,335544320,by decide,by decide⟩ : ℚ) (⟨475364231,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8800_0_0v (by simp) n8800_0_0t7
private theorem n8800_0_0j8 : SpanFeatureComponent (atomOwner ⟨8800,by decide⟩) 134 (⟨225354771,335544320,by decide,by decide⟩ : ℚ) (⟨475364231,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8800_0_0v (by simp) n8800_0_0t8
private theorem n8800_0_0j9 : SpanFeatureComponent (atomOwner ⟨8800,by decide⟩) 134 (⟨225354771,335544320,by decide,by decide⟩ : ℚ) (⟨475364231,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8800_0_0v (by simp) n8800_0_0t9
private theorem n8800_0_0j4 : SpanFeatureComponent (atomOwner ⟨8800,by decide⟩) 134 (⟨225354771,335544320,by decide,by decide⟩ : ℚ) (⟨475364231,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8800_valid endpointValue8801_valid endpointPass8800_4
private theorem n8800_0_0j10 : SpanFeatureComponent (atomOwner ⟨8800,by decide⟩) 134 (⟨225354771,335544320,by decide,by decide⟩ : ℚ) (⟨475364231,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8800_valid endpointValue8801_valid endpointPass8800_10
theorem atomReplay8800 : Numerics.SpanFeatureBounds (atomOwner ⟨8800,by decide⟩) (atomSpan ⟨8800,by decide⟩) (atomLeft ⟨8800,by decide⟩) (atomRight ⟨8800,by decide⟩) := by
  have hs : atomSpan ⟨8800,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8800,by decide⟩ = (⟨225354771,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8800,by decide⟩ = (⟨475364231,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8800_0_0j0
  · exact n8800_0_0j1
  · exact n8800_0_0j2
  · exact n8800_0_0j3
  · exact n8800_0_0j4
  · exact n8800_0_0j5
  · exact n8800_0_0j6
  · exact n8800_0_0j7
  · exact n8800_0_0j8
  · exact n8800_0_0j9
  · exact n8800_0_0j10
private theorem n8801_0_0j0 : SpanFeatureComponent (atomOwner ⟨8801,by decide⟩) 134 (⟨475364231,707788800,by decide,by decide⟩ : ℚ) (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8801_0_0v (by simp) n8801_0_0t0
private theorem n8801_0_0j1 : SpanFeatureComponent (atomOwner ⟨8801,by decide⟩) 134 (⟨475364231,707788800,by decide,by decide⟩ : ℚ) (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8801_0_0v (by simp) n8801_0_0t1
private theorem n8801_0_0j2 : SpanFeatureComponent (atomOwner ⟨8801,by decide⟩) 134 (⟨475364231,707788800,by decide,by decide⟩ : ℚ) (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8801_0_0v (by simp) n8801_0_0t2
private theorem n8801_0_0j3 : SpanFeatureComponent (atomOwner ⟨8801,by decide⟩) 134 (⟨475364231,707788800,by decide,by decide⟩ : ℚ) (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8801_0_0v (by simp) n8801_0_0t3
private theorem n8801_0_0j5 : SpanFeatureComponent (atomOwner ⟨8801,by decide⟩) 134 (⟨475364231,707788800,by decide,by decide⟩ : ℚ) (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8801_0_0v (by simp) n8801_0_0t5
private theorem n8801_0_0j6 : SpanFeatureComponent (atomOwner ⟨8801,by decide⟩) 134 (⟨475364231,707788800,by decide,by decide⟩ : ℚ) (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8801_0_0v (fun _ => activeSpan134) n8801_0_0t6
private theorem n8801_0_0j7 : SpanFeatureComponent (atomOwner ⟨8801,by decide⟩) 134 (⟨475364231,707788800,by decide,by decide⟩ : ℚ) (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8801_0_0v (by simp) n8801_0_0t7
private theorem n8801_0_0j8 : SpanFeatureComponent (atomOwner ⟨8801,by decide⟩) 134 (⟨475364231,707788800,by decide,by decide⟩ : ℚ) (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8801_0_0v (by simp) n8801_0_0t8
private theorem n8801_0_0j9 : SpanFeatureComponent (atomOwner ⟨8801,by decide⟩) 134 (⟨475364231,707788800,by decide,by decide⟩ : ℚ) (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8801_0_0v (by simp) n8801_0_0t9
private theorem n8801_0_0j4 : SpanFeatureComponent (atomOwner ⟨8801,by decide⟩) 134 (⟨475364231,707788800,by decide,by decide⟩ : ℚ) (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8801_valid endpointValue8802_valid endpointPass8801_4
private theorem n8801_0_0j10 : SpanFeatureComponent (atomOwner ⟨8801,by decide⟩) 134 (⟨475364231,707788800,by decide,by decide⟩ : ℚ) (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8801_valid endpointValue8802_valid endpointPass8801_10
theorem atomReplay8801 : Numerics.SpanFeatureBounds (atomOwner ⟨8801,by decide⟩) (atomSpan ⟨8801,by decide⟩) (atomLeft ⟨8801,by decide⟩) (atomRight ⟨8801,by decide⟩) := by
  have hs : atomSpan ⟨8801,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8801,by decide⟩ = (⟨475364231,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8801,by decide⟩ = (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8801_0_0j0
  · exact n8801_0_0j1
  · exact n8801_0_0j2
  · exact n8801_0_0j3
  · exact n8801_0_0j4
  · exact n8801_0_0j5
  · exact n8801_0_0j6
  · exact n8801_0_0j7
  · exact n8801_0_0j8
  · exact n8801_0_0j9
  · exact n8801_0_0j10
private theorem n8802_0_0j0 : SpanFeatureComponent (atomOwner ⟨8802,by decide⟩) 134 (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) (⟨140852527,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8802_0_0v (by simp) n8802_0_0t0
private theorem n8802_0_0j1 : SpanFeatureComponent (atomOwner ⟨8802,by decide⟩) 134 (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) (⟨140852527,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8802_0_0v (by simp) n8802_0_0t1
private theorem n8802_0_0j2 : SpanFeatureComponent (atomOwner ⟨8802,by decide⟩) 134 (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) (⟨140852527,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8802_0_0v (by simp) n8802_0_0t2
private theorem n8802_0_0j3 : SpanFeatureComponent (atomOwner ⟨8802,by decide⟩) 134 (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) (⟨140852527,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8802_0_0v (by simp) n8802_0_0t3
private theorem n8802_0_0j5 : SpanFeatureComponent (atomOwner ⟨8802,by decide⟩) 134 (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) (⟨140852527,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8802_0_0v (by simp) n8802_0_0t5
private theorem n8802_0_0j6 : SpanFeatureComponent (atomOwner ⟨8802,by decide⟩) 134 (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) (⟨140852527,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8802_0_0v (fun _ => activeSpan134) n8802_0_0t6
private theorem n8802_0_0j7 : SpanFeatureComponent (atomOwner ⟨8802,by decide⟩) 134 (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) (⟨140852527,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8802_0_0v (by simp) n8802_0_0t7
private theorem n8802_0_0j8 : SpanFeatureComponent (atomOwner ⟨8802,by decide⟩) 134 (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) (⟨140852527,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8802_0_0v (by simp) n8802_0_0t8
private theorem n8802_0_0j9 : SpanFeatureComponent (atomOwner ⟨8802,by decide⟩) 134 (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) (⟨140852527,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8802_0_0v (by simp) n8802_0_0t9
private theorem n8802_0_0j4 : SpanFeatureComponent (atomOwner ⟨8802,by decide⟩) 134 (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) (⟨140852527,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8802_valid endpointValue8803_valid endpointPass8802_4
private theorem n8802_0_0j10 : SpanFeatureComponent (atomOwner ⟨8802,by decide⟩) 134 (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) (⟨140852527,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8802_valid endpointValue8803_valid endpointPass8802_10
theorem atomReplay8802 : Numerics.SpanFeatureBounds (atomOwner ⟨8802,by decide⟩) (atomSpan ⟨8802,by decide⟩) (atomLeft ⟨8802,by decide⟩) (atomRight ⟨8802,by decide⟩) := by
  have hs : atomSpan ⟨8802,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8802,by decide⟩ = (⟨6084745607,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8802,by decide⟩ = (⟨140852527,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8802_0_0j0
  · exact n8802_0_0j1
  · exact n8802_0_0j2
  · exact n8802_0_0j3
  · exact n8802_0_0j4
  · exact n8802_0_0j5
  · exact n8802_0_0j6
  · exact n8802_0_0j7
  · exact n8802_0_0j8
  · exact n8802_0_0j9
  · exact n8802_0_0j10
private theorem n8803_0_0j0 : SpanFeatureComponent (atomOwner ⟨8803,by decide⟩) 134 (⟨140852527,209715200,by decide,by decide⟩ : ℚ) (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8803_0_0v (by simp) n8803_0_0t0
private theorem n8803_0_0j1 : SpanFeatureComponent (atomOwner ⟨8803,by decide⟩) 134 (⟨140852527,209715200,by decide,by decide⟩ : ℚ) (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8803_0_0v (by simp) n8803_0_0t1
private theorem n8803_0_0j2 : SpanFeatureComponent (atomOwner ⟨8803,by decide⟩) 134 (⟨140852527,209715200,by decide,by decide⟩ : ℚ) (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8803_0_0v (by simp) n8803_0_0t2
private theorem n8803_0_0j3 : SpanFeatureComponent (atomOwner ⟨8803,by decide⟩) 134 (⟨140852527,209715200,by decide,by decide⟩ : ℚ) (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8803_0_0v (by simp) n8803_0_0t3
private theorem n8803_0_0j5 : SpanFeatureComponent (atomOwner ⟨8803,by decide⟩) 134 (⟨140852527,209715200,by decide,by decide⟩ : ℚ) (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8803_0_0v (by simp) n8803_0_0t5
private theorem n8803_0_0j6 : SpanFeatureComponent (atomOwner ⟨8803,by decide⟩) 134 (⟨140852527,209715200,by decide,by decide⟩ : ℚ) (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8803_0_0v (fun _ => activeSpan134) n8803_0_0t6
private theorem n8803_0_0j7 : SpanFeatureComponent (atomOwner ⟨8803,by decide⟩) 134 (⟨140852527,209715200,by decide,by decide⟩ : ℚ) (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8803_0_0v (by simp) n8803_0_0t7
private theorem n8803_0_0j8 : SpanFeatureComponent (atomOwner ⟨8803,by decide⟩) 134 (⟨140852527,209715200,by decide,by decide⟩ : ℚ) (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8803_0_0v (by simp) n8803_0_0t8
private theorem n8803_0_0j9 : SpanFeatureComponent (atomOwner ⟨8803,by decide⟩) 134 (⟨140852527,209715200,by decide,by decide⟩ : ℚ) (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8803_0_0v (by simp) n8803_0_0t9
private theorem n8803_0_0j4 : SpanFeatureComponent (atomOwner ⟨8803,by decide⟩) 134 (⟨140852527,209715200,by decide,by decide⟩ : ℚ) (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8803_valid endpointValue8804_valid endpointPass8803_4
private theorem n8803_0_0j10 : SpanFeatureComponent (atomOwner ⟨8803,by decide⟩) 134 (⟨140852527,209715200,by decide,by decide⟩ : ℚ) (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8803_valid endpointValue8804_valid endpointPass8803_10
theorem atomReplay8803 : Numerics.SpanFeatureBounds (atomOwner ⟨8803,by decide⟩) (atomSpan ⟨8803,by decide⟩) (atomLeft ⟨8803,by decide⟩) (atomRight ⟨8803,by decide⟩) := by
  have hs : atomSpan ⟨8803,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8803,by decide⟩ = (⟨140852527,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8803,by decide⟩ = (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8803_0_0j0
  · exact n8803_0_0j1
  · exact n8803_0_0j2
  · exact n8803_0_0j3
  · exact n8803_0_0j4
  · exact n8803_0_0j5
  · exact n8803_0_0j6
  · exact n8803_0_0j7
  · exact n8803_0_0j8
  · exact n8803_0_0j9
  · exact n8803_0_0j10
private theorem n8804_0_0j0 : SpanFeatureComponent (atomOwner ⟨8804,by decide⟩) 134 (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) (⟨11884759,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8804_0_0v (by simp) n8804_0_0t0
private theorem n8804_0_0j1 : SpanFeatureComponent (atomOwner ⟨8804,by decide⟩) 134 (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) (⟨11884759,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8804_0_0v (by simp) n8804_0_0t1
private theorem n8804_0_0j2 : SpanFeatureComponent (atomOwner ⟨8804,by decide⟩) 134 (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) (⟨11884759,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8804_0_0v (by simp) n8804_0_0t2
private theorem n8804_0_0j3 : SpanFeatureComponent (atomOwner ⟨8804,by decide⟩) 134 (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) (⟨11884759,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8804_0_0v (by simp) n8804_0_0t3
private theorem n8804_0_0j5 : SpanFeatureComponent (atomOwner ⟨8804,by decide⟩) 134 (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) (⟨11884759,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8804_0_0v (by simp) n8804_0_0t5
private theorem n8804_0_0j6 : SpanFeatureComponent (atomOwner ⟨8804,by decide⟩) 134 (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) (⟨11884759,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8804_0_0v (fun _ => activeSpan134) n8804_0_0t6
private theorem n8804_0_0j7 : SpanFeatureComponent (atomOwner ⟨8804,by decide⟩) 134 (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) (⟨11884759,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8804_0_0v (by simp) n8804_0_0t7
private theorem n8804_0_0j8 : SpanFeatureComponent (atomOwner ⟨8804,by decide⟩) 134 (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) (⟨11884759,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8804_0_0v (by simp) n8804_0_0t8
private theorem n8804_0_0j9 : SpanFeatureComponent (atomOwner ⟨8804,by decide⟩) 134 (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) (⟨11884759,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8804_0_0v (by simp) n8804_0_0t9
private theorem n8804_0_0j4 : SpanFeatureComponent (atomOwner ⟨8804,by decide⟩) 134 (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) (⟨11884759,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8804_valid endpointValue8805_valid endpointPass8804_4
private theorem n8804_0_0j10 : SpanFeatureComponent (atomOwner ⟨8804,by decide⟩) 134 (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) (⟨11884759,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8804_valid endpointValue8805_valid endpointPass8804_10
theorem atomReplay8804 : Numerics.SpanFeatureBounds (atomOwner ⟨8804,by decide⟩) (atomSpan ⟨8804,by decide⟩) (atomLeft ⟨8804,by decide⟩) (atomRight ⟨8804,by decide⟩) := by
  have hs : atomSpan ⟨8804,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8804,by decide⟩ = (⟨30424564169,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8804,by decide⟩ = (⟨11884759,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8804_0_0j0
  · exact n8804_0_0j1
  · exact n8804_0_0j2
  · exact n8804_0_0j3
  · exact n8804_0_0j4
  · exact n8804_0_0j5
  · exact n8804_0_0j6
  · exact n8804_0_0j7
  · exact n8804_0_0j8
  · exact n8804_0_0j9
  · exact n8804_0_0j10
private theorem n8805_0_0j0 : SpanFeatureComponent (atomOwner ⟨8805,by decide⟩) 134 (⟨11884759,17694720,by decide,by decide⟩ : ℚ) (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8805_0_0v (by simp) n8805_0_0t0
private theorem n8805_0_0j1 : SpanFeatureComponent (atomOwner ⟨8805,by decide⟩) 134 (⟨11884759,17694720,by decide,by decide⟩ : ℚ) (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8805_0_0v (by simp) n8805_0_0t1
private theorem n8805_0_0j2 : SpanFeatureComponent (atomOwner ⟨8805,by decide⟩) 134 (⟨11884759,17694720,by decide,by decide⟩ : ℚ) (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8805_0_0v (by simp) n8805_0_0t2
private theorem n8805_0_0j3 : SpanFeatureComponent (atomOwner ⟨8805,by decide⟩) 134 (⟨11884759,17694720,by decide,by decide⟩ : ℚ) (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8805_0_0v (by simp) n8805_0_0t3
private theorem n8805_0_0j5 : SpanFeatureComponent (atomOwner ⟨8805,by decide⟩) 134 (⟨11884759,17694720,by decide,by decide⟩ : ℚ) (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8805_0_0v (by simp) n8805_0_0t5
private theorem n8805_0_0j6 : SpanFeatureComponent (atomOwner ⟨8805,by decide⟩) 134 (⟨11884759,17694720,by decide,by decide⟩ : ℚ) (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8805_0_0v (fun _ => activeSpan134) n8805_0_0t6
private theorem n8805_0_0j7 : SpanFeatureComponent (atomOwner ⟨8805,by decide⟩) 134 (⟨11884759,17694720,by decide,by decide⟩ : ℚ) (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8805_0_0v (by simp) n8805_0_0t7
private theorem n8805_0_0j8 : SpanFeatureComponent (atomOwner ⟨8805,by decide⟩) 134 (⟨11884759,17694720,by decide,by decide⟩ : ℚ) (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8805_0_0v (by simp) n8805_0_0t8
private theorem n8805_0_0j9 : SpanFeatureComponent (atomOwner ⟨8805,by decide⟩) 134 (⟨11884759,17694720,by decide,by decide⟩ : ℚ) (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8805_0_0v (by simp) n8805_0_0t9
private theorem n8805_0_0j4 : SpanFeatureComponent (atomOwner ⟨8805,by decide⟩) 134 (⟨11884759,17694720,by decide,by decide⟩ : ℚ) (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8805_valid endpointValue8806_valid endpointPass8805_4
private theorem n8805_0_0j10 : SpanFeatureComponent (atomOwner ⟨8805,by decide⟩) 134 (⟨11884759,17694720,by decide,by decide⟩ : ℚ) (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8805_valid endpointValue8806_valid endpointPass8805_10
theorem atomReplay8805 : Numerics.SpanFeatureBounds (atomOwner ⟨8805,by decide⟩) (atomSpan ⟨8805,by decide⟩) (atomLeft ⟨8805,by decide⟩) (atomRight ⟨8805,by decide⟩) := by
  have hs : atomSpan ⟨8805,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8805,by decide⟩ = (⟨11884759,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8805,by decide⟩ = (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8805_0_0j0
  · exact n8805_0_0j1
  · exact n8805_0_0j2
  · exact n8805_0_0j3
  · exact n8805_0_0j4
  · exact n8805_0_0j5
  · exact n8805_0_0j6
  · exact n8805_0_0j7
  · exact n8805_0_0j8
  · exact n8805_0_0j9
  · exact n8805_0_0j10
private theorem n8806_0_0j0 : SpanFeatureComponent (atomOwner ⟨8806,by decide⟩) 134 (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8806_0_0v (by simp) n8806_0_0t0
private theorem n8806_0_0j1 : SpanFeatureComponent (atomOwner ⟨8806,by decide⟩) 134 (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8806_0_0v (by simp) n8806_0_0t1
private theorem n8806_0_0j2 : SpanFeatureComponent (atomOwner ⟨8806,by decide⟩) 134 (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8806_0_0v (by simp) n8806_0_0t2
private theorem n8806_0_0j3 : SpanFeatureComponent (atomOwner ⟨8806,by decide⟩) 134 (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8806_0_0v (by simp) n8806_0_0t3
private theorem n8806_0_0j5 : SpanFeatureComponent (atomOwner ⟨8806,by decide⟩) 134 (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8806_0_0v (by simp) n8806_0_0t5
private theorem n8806_0_0j6 : SpanFeatureComponent (atomOwner ⟨8806,by decide⟩) 134 (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8806_0_0v (fun _ => activeSpan134) n8806_0_0t6
private theorem n8806_0_0j7 : SpanFeatureComponent (atomOwner ⟨8806,by decide⟩) 134 (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8806_0_0v (by simp) n8806_0_0t7
private theorem n8806_0_0j8 : SpanFeatureComponent (atomOwner ⟨8806,by decide⟩) 134 (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8806_0_0v (by simp) n8806_0_0t8
private theorem n8806_0_0j9 : SpanFeatureComponent (atomOwner ⟨8806,by decide⟩) 134 (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8806_0_0v (by simp) n8806_0_0t9
private theorem n8806_0_0j4 : SpanFeatureComponent (atomOwner ⟨8806,by decide⟩) 134 (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8806_valid endpointValue8807_valid endpointPass8806_4
private theorem n8806_0_0j10 : SpanFeatureComponent (atomOwner ⟨8806,by decide⟩) 134 (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8806_valid endpointValue8807_valid endpointPass8806_10
theorem atomReplay8806 : Numerics.SpanFeatureBounds (atomOwner ⟨8806,by decide⟩) (atomSpan ⟨8806,by decide⟩) (atomLeft ⟨8806,by decide⟩) (atomRight ⟨8806,by decide⟩) := by
  have hs : atomSpan ⟨8806,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8806,by decide⟩ = (⟨1126866757,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8806,by decide⟩ = (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8806_0_0j0
  · exact n8806_0_0j1
  · exact n8806_0_0j2
  · exact n8806_0_0j3
  · exact n8806_0_0j4
  · exact n8806_0_0j5
  · exact n8806_0_0j6
  · exact n8806_0_0j7
  · exact n8806_0_0j8
  · exact n8806_0_0j9
  · exact n8806_0_0j10
private theorem n8807_0_0j0 : SpanFeatureComponent (atomOwner ⟨8807,by decide⟩) 134 (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8807_0_0v (by simp) n8807_0_0t0
private theorem n8807_0_0j1 : SpanFeatureComponent (atomOwner ⟨8807,by decide⟩) 134 (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8807_0_0v (by simp) n8807_0_0t1
private theorem n8807_0_0j2 : SpanFeatureComponent (atomOwner ⟨8807,by decide⟩) 134 (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8807_0_0v (by simp) n8807_0_0t2
private theorem n8807_0_0j3 : SpanFeatureComponent (atomOwner ⟨8807,by decide⟩) 134 (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8807_0_0v (by simp) n8807_0_0t3
private theorem n8807_0_0j5 : SpanFeatureComponent (atomOwner ⟨8807,by decide⟩) 134 (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8807_0_0v (by simp) n8807_0_0t5
private theorem n8807_0_0j6 : SpanFeatureComponent (atomOwner ⟨8807,by decide⟩) 134 (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8807_0_0v (fun _ => activeSpan134) n8807_0_0t6
private theorem n8807_0_0j7 : SpanFeatureComponent (atomOwner ⟨8807,by decide⟩) 134 (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8807_0_0v (by simp) n8807_0_0t7
private theorem n8807_0_0j8 : SpanFeatureComponent (atomOwner ⟨8807,by decide⟩) 134 (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8807_0_0v (by simp) n8807_0_0t8
private theorem n8807_0_0j9 : SpanFeatureComponent (atomOwner ⟨8807,by decide⟩) 134 (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8807_0_0v (by simp) n8807_0_0t9
private theorem n8807_0_0j4 : SpanFeatureComponent (atomOwner ⟨8807,by decide⟩) 134 (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8807_valid endpointValue8808_valid endpointPass8807_4
private theorem n8807_0_0j10 : SpanFeatureComponent (atomOwner ⟨8807,by decide⟩) 134 (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8807_valid endpointValue8808_valid endpointPass8807_10
theorem atomReplay8807 : Numerics.SpanFeatureBounds (atomOwner ⟨8807,by decide⟩) (atomSpan ⟨8807,by decide⟩) (atomLeft ⟨8807,by decide⟩) (atomRight ⟨8807,by decide⟩) := by
  have hs : atomSpan ⟨8807,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8807,by decide⟩ = (⟨760645559,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8807,by decide⟩ = (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8807_0_0j0
  · exact n8807_0_0j1
  · exact n8807_0_0j2
  · exact n8807_0_0j3
  · exact n8807_0_0j4
  · exact n8807_0_0j5
  · exact n8807_0_0j6
  · exact n8807_0_0j7
  · exact n8807_0_0j8
  · exact n8807_0_0j9
  · exact n8807_0_0j10
private theorem n8808_0_0j0 : SpanFeatureComponent (atomOwner ⟨8808,by decide⟩) 134 (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) (⟨17608023,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8808_0_0v (by simp) n8808_0_0t0
private theorem n8808_0_0j1 : SpanFeatureComponent (atomOwner ⟨8808,by decide⟩) 134 (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) (⟨17608023,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8808_0_0v (by simp) n8808_0_0t1
private theorem n8808_0_0j2 : SpanFeatureComponent (atomOwner ⟨8808,by decide⟩) 134 (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) (⟨17608023,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8808_0_0v (by simp) n8808_0_0t2
private theorem n8808_0_0j3 : SpanFeatureComponent (atomOwner ⟨8808,by decide⟩) 134 (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) (⟨17608023,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8808_0_0v (by simp) n8808_0_0t3
private theorem n8808_0_0j5 : SpanFeatureComponent (atomOwner ⟨8808,by decide⟩) 134 (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) (⟨17608023,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8808_0_0v (by simp) n8808_0_0t5
private theorem n8808_0_0j6 : SpanFeatureComponent (atomOwner ⟨8808,by decide⟩) 134 (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) (⟨17608023,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8808_0_0v (fun _ => activeSpan134) n8808_0_0t6
private theorem n8808_0_0j7 : SpanFeatureComponent (atomOwner ⟨8808,by decide⟩) 134 (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) (⟨17608023,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8808_0_0v (by simp) n8808_0_0t7
private theorem n8808_0_0j8 : SpanFeatureComponent (atomOwner ⟨8808,by decide⟩) 134 (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) (⟨17608023,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8808_0_0v (by simp) n8808_0_0t8
private theorem n8808_0_0j9 : SpanFeatureComponent (atomOwner ⟨8808,by decide⟩) 134 (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) (⟨17608023,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8808_0_0v (by simp) n8808_0_0t9
private theorem n8808_0_0j4 : SpanFeatureComponent (atomOwner ⟨8808,by decide⟩) 134 (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) (⟨17608023,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8808_valid endpointValue8809_valid endpointPass8808_4
private theorem n8808_0_0j10 : SpanFeatureComponent (atomOwner ⟨8808,by decide⟩) 134 (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) (⟨17608023,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8808_valid endpointValue8809_valid endpointPass8808_10
theorem atomReplay8808 : Numerics.SpanFeatureBounds (atomOwner ⟨8808,by decide⟩) (atomSpan ⟨8808,by decide⟩) (atomLeft ⟨8808,by decide⟩) (atomRight ⟨8808,by decide⟩) := by
  have hs : atomSpan ⟨8808,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8808,by decide⟩ = (⟨30426242797,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8808,by decide⟩ = (⟨17608023,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8808_0_0j0
  · exact n8808_0_0j1
  · exact n8808_0_0j2
  · exact n8808_0_0j3
  · exact n8808_0_0j4
  · exact n8808_0_0j5
  · exact n8808_0_0j6
  · exact n8808_0_0j7
  · exact n8808_0_0j8
  · exact n8808_0_0j9
  · exact n8808_0_0j10
private theorem n8809_0_0j0 : SpanFeatureComponent (atomOwner ⟨8809,by decide⟩) 134 (⟨17608023,26214400,by decide,by decide⟩ : ℚ) (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8809_0_0v (by simp) n8809_0_0t0
private theorem n8809_0_0j1 : SpanFeatureComponent (atomOwner ⟨8809,by decide⟩) 134 (⟨17608023,26214400,by decide,by decide⟩ : ℚ) (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8809_0_0v (by simp) n8809_0_0t1
private theorem n8809_0_0j2 : SpanFeatureComponent (atomOwner ⟨8809,by decide⟩) 134 (⟨17608023,26214400,by decide,by decide⟩ : ℚ) (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8809_0_0v (by simp) n8809_0_0t2
private theorem n8809_0_0j3 : SpanFeatureComponent (atomOwner ⟨8809,by decide⟩) 134 (⟨17608023,26214400,by decide,by decide⟩ : ℚ) (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8809_0_0v (by simp) n8809_0_0t3
private theorem n8809_0_0j5 : SpanFeatureComponent (atomOwner ⟨8809,by decide⟩) 134 (⟨17608023,26214400,by decide,by decide⟩ : ℚ) (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8809_0_0v (by simp) n8809_0_0t5
private theorem n8809_0_0j6 : SpanFeatureComponent (atomOwner ⟨8809,by decide⟩) 134 (⟨17608023,26214400,by decide,by decide⟩ : ℚ) (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8809_0_0v (fun _ => activeSpan134) n8809_0_0t6
private theorem n8809_0_0j7 : SpanFeatureComponent (atomOwner ⟨8809,by decide⟩) 134 (⟨17608023,26214400,by decide,by decide⟩ : ℚ) (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8809_0_0v (by simp) n8809_0_0t7
private theorem n8809_0_0j8 : SpanFeatureComponent (atomOwner ⟨8809,by decide⟩) 134 (⟨17608023,26214400,by decide,by decide⟩ : ℚ) (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8809_0_0v (by simp) n8809_0_0t8
private theorem n8809_0_0j9 : SpanFeatureComponent (atomOwner ⟨8809,by decide⟩) 134 (⟨17608023,26214400,by decide,by decide⟩ : ℚ) (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8809_0_0v (by simp) n8809_0_0t9
private theorem n8809_0_0j4 : SpanFeatureComponent (atomOwner ⟨8809,by decide⟩) 134 (⟨17608023,26214400,by decide,by decide⟩ : ℚ) (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8809_valid endpointValue8810_valid endpointPass8809_4
private theorem n8809_0_0j10 : SpanFeatureComponent (atomOwner ⟨8809,by decide⟩) 134 (⟨17608023,26214400,by decide,by decide⟩ : ℚ) (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8809_valid endpointValue8810_valid endpointPass8809_10
theorem atomReplay8809 : Numerics.SpanFeatureBounds (atomOwner ⟨8809,by decide⟩) (atomSpan ⟨8809,by decide⟩) (atomLeft ⟨8809,by decide⟩) (atomRight ⟨8809,by decide⟩) := by
  have hs : atomSpan ⟨8809,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8809,by decide⟩ = (⟨17608023,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8809,by decide⟩ = (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8809_0_0j0
  · exact n8809_0_0j1
  · exact n8809_0_0j2
  · exact n8809_0_0j3
  · exact n8809_0_0j4
  · exact n8809_0_0j5
  · exact n8809_0_0j6
  · exact n8809_0_0j7
  · exact n8809_0_0j8
  · exact n8809_0_0j9
  · exact n8809_0_0j10
private theorem n8810_0_0j0 : SpanFeatureComponent (atomOwner ⟨8810,by decide⟩) 134 (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8810_0_0v (by simp) n8810_0_0t0
private theorem n8810_0_0j1 : SpanFeatureComponent (atomOwner ⟨8810,by decide⟩) 134 (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8810_0_0v (by simp) n8810_0_0t1
private theorem n8810_0_0j2 : SpanFeatureComponent (atomOwner ⟨8810,by decide⟩) 134 (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8810_0_0v (by simp) n8810_0_0t2
private theorem n8810_0_0j3 : SpanFeatureComponent (atomOwner ⟨8810,by decide⟩) 134 (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8810_0_0v (by simp) n8810_0_0t3
private theorem n8810_0_0j5 : SpanFeatureComponent (atomOwner ⟨8810,by decide⟩) 134 (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8810_0_0v (by simp) n8810_0_0t5
private theorem n8810_0_0j6 : SpanFeatureComponent (atomOwner ⟨8810,by decide⟩) 134 (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8810_0_0v (fun _ => activeSpan134) n8810_0_0t6
private theorem n8810_0_0j7 : SpanFeatureComponent (atomOwner ⟨8810,by decide⟩) 134 (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8810_0_0v (by simp) n8810_0_0t7
private theorem n8810_0_0j8 : SpanFeatureComponent (atomOwner ⟨8810,by decide⟩) 134 (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8810_0_0v (by simp) n8810_0_0t8
private theorem n8810_0_0j9 : SpanFeatureComponent (atomOwner ⟨8810,by decide⟩) 134 (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8810_0_0v (by simp) n8810_0_0t9
private theorem n8810_0_0j4 : SpanFeatureComponent (atomOwner ⟨8810,by decide⟩) 134 (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8810_valid endpointValue8811_valid endpointPass8810_4
private theorem n8810_0_0j10 : SpanFeatureComponent (atomOwner ⟨8810,by decide⟩) 134 (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8810_valid endpointValue8811_valid endpointPass8810_10
theorem atomReplay8810 : Numerics.SpanFeatureBounds (atomOwner ⟨8810,by decide⟩) (atomSpan ⟨8810,by decide⟩) (atomLeft ⟨8810,by decide⟩) (atomRight ⟨8810,by decide⟩) := by
  have hs : atomSpan ⟨8810,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8810,by decide⟩ = (⟨6085417039,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8810,by decide⟩ = (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8810_0_0j0
  · exact n8810_0_0j1
  · exact n8810_0_0j2
  · exact n8810_0_0j3
  · exact n8810_0_0j4
  · exact n8810_0_0j5
  · exact n8810_0_0j6
  · exact n8810_0_0j7
  · exact n8810_0_0j8
  · exact n8810_0_0j9
  · exact n8810_0_0j10
private theorem n8811_0_0j0 : SpanFeatureComponent (atomOwner ⟨8811,by decide⟩) 134 (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) (⟨225392071,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8811_0_0v (by simp) n8811_0_0t0
private theorem n8811_0_0j1 : SpanFeatureComponent (atomOwner ⟨8811,by decide⟩) 134 (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) (⟨225392071,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8811_0_0v (by simp) n8811_0_0t1
private theorem n8811_0_0j2 : SpanFeatureComponent (atomOwner ⟨8811,by decide⟩) 134 (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) (⟨225392071,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8811_0_0v (by simp) n8811_0_0t2
private theorem n8811_0_0j3 : SpanFeatureComponent (atomOwner ⟨8811,by decide⟩) 134 (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) (⟨225392071,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8811_0_0v (by simp) n8811_0_0t3
private theorem n8811_0_0j5 : SpanFeatureComponent (atomOwner ⟨8811,by decide⟩) 134 (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) (⟨225392071,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8811_0_0v (by simp) n8811_0_0t5
private theorem n8811_0_0j6 : SpanFeatureComponent (atomOwner ⟨8811,by decide⟩) 134 (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) (⟨225392071,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8811_0_0v (fun _ => activeSpan134) n8811_0_0t6
private theorem n8811_0_0j7 : SpanFeatureComponent (atomOwner ⟨8811,by decide⟩) 134 (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) (⟨225392071,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8811_0_0v (by simp) n8811_0_0t7
private theorem n8811_0_0j8 : SpanFeatureComponent (atomOwner ⟨8811,by decide⟩) 134 (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) (⟨225392071,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8811_0_0v (by simp) n8811_0_0t8
private theorem n8811_0_0j9 : SpanFeatureComponent (atomOwner ⟨8811,by decide⟩) 134 (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) (⟨225392071,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8811_0_0v (by simp) n8811_0_0t9
private theorem n8811_0_0j4 : SpanFeatureComponent (atomOwner ⟨8811,by decide⟩) 134 (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) (⟨225392071,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8811_valid endpointValue8812_valid endpointPass8811_4
private theorem n8811_0_0j10 : SpanFeatureComponent (atomOwner ⟨8811,by decide⟩) 134 (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) (⟨225392071,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8811_valid endpointValue8812_valid endpointPass8811_10
theorem atomReplay8811 : Numerics.SpanFeatureBounds (atomOwner ⟨8811,by decide⟩) (atomSpan ⟨8811,by decide⟩) (atomLeft ⟨8811,by decide⟩) (atomRight ⟨8811,by decide⟩) := by
  have hs : atomSpan ⟨8811,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8811,by decide⟩ = (⟨3803438393,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8811,by decide⟩ = (⟨225392071,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8811_0_0j0
  · exact n8811_0_0j1
  · exact n8811_0_0j2
  · exact n8811_0_0j3
  · exact n8811_0_0j4
  · exact n8811_0_0j5
  · exact n8811_0_0j6
  · exact n8811_0_0j7
  · exact n8811_0_0j8
  · exact n8811_0_0j9
  · exact n8811_0_0j10
private theorem n8812_0_0j0 : SpanFeatureComponent (atomOwner ⟨8812,by decide⟩) 134 (⟨225392071,335544320,by decide,by decide⟩ : ℚ) (⟨7428797,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8812_0_0v (by simp) n8812_0_0t0
private theorem n8812_0_0j1 : SpanFeatureComponent (atomOwner ⟨8812,by decide⟩) 134 (⟨225392071,335544320,by decide,by decide⟩ : ℚ) (⟨7428797,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8812_0_0v (by simp) n8812_0_0t1
private theorem n8812_0_0j2 : SpanFeatureComponent (atomOwner ⟨8812,by decide⟩) 134 (⟨225392071,335544320,by decide,by decide⟩ : ℚ) (⟨7428797,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8812_0_0v (by simp) n8812_0_0t2
private theorem n8812_0_0j3 : SpanFeatureComponent (atomOwner ⟨8812,by decide⟩) 134 (⟨225392071,335544320,by decide,by decide⟩ : ℚ) (⟨7428797,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8812_0_0v (by simp) n8812_0_0t3
private theorem n8812_0_0j5 : SpanFeatureComponent (atomOwner ⟨8812,by decide⟩) 134 (⟨225392071,335544320,by decide,by decide⟩ : ℚ) (⟨7428797,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8812_0_0v (by simp) n8812_0_0t5
private theorem n8812_0_0j6 : SpanFeatureComponent (atomOwner ⟨8812,by decide⟩) 134 (⟨225392071,335544320,by decide,by decide⟩ : ℚ) (⟨7428797,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8812_0_0v (fun _ => activeSpan134) n8812_0_0t6
private theorem n8812_0_0j7 : SpanFeatureComponent (atomOwner ⟨8812,by decide⟩) 134 (⟨225392071,335544320,by decide,by decide⟩ : ℚ) (⟨7428797,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8812_0_0v (by simp) n8812_0_0t7
private theorem n8812_0_0j8 : SpanFeatureComponent (atomOwner ⟨8812,by decide⟩) 134 (⟨225392071,335544320,by decide,by decide⟩ : ℚ) (⟨7428797,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8812_0_0v (by simp) n8812_0_0t8
private theorem n8812_0_0j9 : SpanFeatureComponent (atomOwner ⟨8812,by decide⟩) 134 (⟨225392071,335544320,by decide,by decide⟩ : ℚ) (⟨7428797,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8812_0_0v (by simp) n8812_0_0t9
private theorem n8812_0_0j4 : SpanFeatureComponent (atomOwner ⟨8812,by decide⟩) 134 (⟨225392071,335544320,by decide,by decide⟩ : ℚ) (⟨7428797,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8812_valid endpointValue8813_valid endpointPass8812_4
private theorem n8812_0_0j10 : SpanFeatureComponent (atomOwner ⟨8812,by decide⟩) 134 (⟨225392071,335544320,by decide,by decide⟩ : ℚ) (⟨7428797,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8812_valid endpointValue8813_valid endpointPass8812_10
theorem atomReplay8812 : Numerics.SpanFeatureBounds (atomOwner ⟨8812,by decide⟩) (atomSpan ⟨8812,by decide⟩) (atomLeft ⟨8812,by decide⟩) (atomRight ⟨8812,by decide⟩) := by
  have hs : atomSpan ⟨8812,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8812,by decide⟩ = (⟨225392071,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8812,by decide⟩ = (⟨7428797,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8812_0_0j0
  · exact n8812_0_0j1
  · exact n8812_0_0j2
  · exact n8812_0_0j3
  · exact n8812_0_0j4
  · exact n8812_0_0j5
  · exact n8812_0_0j6
  · exact n8812_0_0j7
  · exact n8812_0_0j8
  · exact n8812_0_0j9
  · exact n8812_0_0j10
private theorem n8813_0_0j0 : SpanFeatureComponent (atomOwner ⟨8813,by decide⟩) 134 (⟨7428797,11059200,by decide,by decide⟩ : ℚ) (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8813_0_0v (by simp) n8813_0_0t0
private theorem n8813_0_0j1 : SpanFeatureComponent (atomOwner ⟨8813,by decide⟩) 134 (⟨7428797,11059200,by decide,by decide⟩ : ℚ) (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8813_0_0v (by simp) n8813_0_0t1
private theorem n8813_0_0j2 : SpanFeatureComponent (atomOwner ⟨8813,by decide⟩) 134 (⟨7428797,11059200,by decide,by decide⟩ : ℚ) (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8813_0_0v (by simp) n8813_0_0t2
private theorem n8813_0_0j3 : SpanFeatureComponent (atomOwner ⟨8813,by decide⟩) 134 (⟨7428797,11059200,by decide,by decide⟩ : ℚ) (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8813_0_0v (by simp) n8813_0_0t3
private theorem n8813_0_0j5 : SpanFeatureComponent (atomOwner ⟨8813,by decide⟩) 134 (⟨7428797,11059200,by decide,by decide⟩ : ℚ) (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8813_0_0v (by simp) n8813_0_0t5
private theorem n8813_0_0j6 : SpanFeatureComponent (atomOwner ⟨8813,by decide⟩) 134 (⟨7428797,11059200,by decide,by decide⟩ : ℚ) (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8813_0_0v (fun _ => activeSpan134) n8813_0_0t6
private theorem n8813_0_0j7 : SpanFeatureComponent (atomOwner ⟨8813,by decide⟩) 134 (⟨7428797,11059200,by decide,by decide⟩ : ℚ) (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8813_0_0v (by simp) n8813_0_0t7
private theorem n8813_0_0j8 : SpanFeatureComponent (atomOwner ⟨8813,by decide⟩) 134 (⟨7428797,11059200,by decide,by decide⟩ : ℚ) (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8813_0_0v (by simp) n8813_0_0t8
private theorem n8813_0_0j9 : SpanFeatureComponent (atomOwner ⟨8813,by decide⟩) 134 (⟨7428797,11059200,by decide,by decide⟩ : ℚ) (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8813_0_0v (by simp) n8813_0_0t9
private theorem n8813_0_0j4 : SpanFeatureComponent (atomOwner ⟨8813,by decide⟩) 134 (⟨7428797,11059200,by decide,by decide⟩ : ℚ) (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8813_valid endpointValue8814_valid endpointPass8813_4
private theorem n8813_0_0j10 : SpanFeatureComponent (atomOwner ⟨8813,by decide⟩) 134 (⟨7428797,11059200,by decide,by decide⟩ : ℚ) (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8813_valid endpointValue8814_valid endpointPass8813_10
theorem atomReplay8813 : Numerics.SpanFeatureBounds (atomOwner ⟨8813,by decide⟩) (atomSpan ⟨8813,by decide⟩) (atomLeft ⟨8813,by decide⟩) (atomRight ⟨8813,by decide⟩) := by
  have hs : atomSpan ⟨8813,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8813,by decide⟩ = (⟨7428797,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8813,by decide⟩ = (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8813_0_0j0
  · exact n8813_0_0j1
  · exact n8813_0_0j2
  · exact n8813_0_0j3
  · exact n8813_0_0j4
  · exact n8813_0_0j5
  · exact n8813_0_0j6
  · exact n8813_0_0j7
  · exact n8813_0_0j8
  · exact n8813_0_0j9
  · exact n8813_0_0j10
private theorem n8814_0_0j0 : SpanFeatureComponent (atomOwner ⟨8814,by decide⟩) 134 (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) (⟨5635037,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8814_0_0v (by simp) n8814_0_0t0
private theorem n8814_0_0j1 : SpanFeatureComponent (atomOwner ⟨8814,by decide⟩) 134 (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) (⟨5635037,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8814_0_0v (by simp) n8814_0_0t1
private theorem n8814_0_0j2 : SpanFeatureComponent (atomOwner ⟨8814,by decide⟩) 134 (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) (⟨5635037,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8814_0_0v (by simp) n8814_0_0t2
private theorem n8814_0_0j3 : SpanFeatureComponent (atomOwner ⟨8814,by decide⟩) 134 (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) (⟨5635037,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8814_0_0v (by simp) n8814_0_0t3
private theorem n8814_0_0j5 : SpanFeatureComponent (atomOwner ⟨8814,by decide⟩) 134 (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) (⟨5635037,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8814_0_0v (by simp) n8814_0_0t5
private theorem n8814_0_0j6 : SpanFeatureComponent (atomOwner ⟨8814,by decide⟩) 134 (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) (⟨5635037,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8814_0_0v (fun _ => activeSpan134) n8814_0_0t6
private theorem n8814_0_0j7 : SpanFeatureComponent (atomOwner ⟨8814,by decide⟩) 134 (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) (⟨5635037,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8814_0_0v (by simp) n8814_0_0t7
private theorem n8814_0_0j8 : SpanFeatureComponent (atomOwner ⟨8814,by decide⟩) 134 (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) (⟨5635037,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8814_0_0v (by simp) n8814_0_0t8
private theorem n8814_0_0j9 : SpanFeatureComponent (atomOwner ⟨8814,by decide⟩) 134 (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) (⟨5635037,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8814_0_0v (by simp) n8814_0_0t9
private theorem n8814_0_0j4 : SpanFeatureComponent (atomOwner ⟨8814,by decide⟩) 134 (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) (⟨5635037,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8814_valid endpointValue8815_valid endpointPass8814_4
private theorem n8814_0_0j10 : SpanFeatureComponent (atomOwner ⟨8814,by decide⟩) 134 (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) (⟨5635037,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8814_valid endpointValue8815_valid endpointPass8814_10
theorem atomReplay8814 : Numerics.SpanFeatureBounds (atomOwner ⟨8814,by decide⟩) (atomSpan ⟨8814,by decide⟩) (atomLeft ⟨8814,by decide⟩) (atomRight ⟨8814,by decide⟩) := by
  have hs : atomSpan ⟨8814,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8814,by decide⟩ = (⟨30428775919,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8814,by decide⟩ = (⟨5635037,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8814_0_0j0
  · exact n8814_0_0j1
  · exact n8814_0_0j2
  · exact n8814_0_0j3
  · exact n8814_0_0j4
  · exact n8814_0_0j5
  · exact n8814_0_0j6
  · exact n8814_0_0j7
  · exact n8814_0_0j8
  · exact n8814_0_0j9
  · exact n8814_0_0j10
private theorem n8815_0_0j0 : SpanFeatureComponent (atomOwner ⟨8815,by decide⟩) 134 (⟨5635037,8388608,by decide,by decide⟩ : ℚ) (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8815_0_0v (by simp) n8815_0_0t0
private theorem n8815_0_0j1 : SpanFeatureComponent (atomOwner ⟨8815,by decide⟩) 134 (⟨5635037,8388608,by decide,by decide⟩ : ℚ) (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8815_0_0v (by simp) n8815_0_0t1
private theorem n8815_0_0j2 : SpanFeatureComponent (atomOwner ⟨8815,by decide⟩) 134 (⟨5635037,8388608,by decide,by decide⟩ : ℚ) (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8815_0_0v (by simp) n8815_0_0t2
private theorem n8815_0_0j3 : SpanFeatureComponent (atomOwner ⟨8815,by decide⟩) 134 (⟨5635037,8388608,by decide,by decide⟩ : ℚ) (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8815_0_0v (by simp) n8815_0_0t3
private theorem n8815_0_0j5 : SpanFeatureComponent (atomOwner ⟨8815,by decide⟩) 134 (⟨5635037,8388608,by decide,by decide⟩ : ℚ) (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8815_0_0v (by simp) n8815_0_0t5
private theorem n8815_0_0j6 : SpanFeatureComponent (atomOwner ⟨8815,by decide⟩) 134 (⟨5635037,8388608,by decide,by decide⟩ : ℚ) (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8815_0_0v (fun _ => activeSpan134) n8815_0_0t6
private theorem n8815_0_0j7 : SpanFeatureComponent (atomOwner ⟨8815,by decide⟩) 134 (⟨5635037,8388608,by decide,by decide⟩ : ℚ) (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8815_0_0v (by simp) n8815_0_0t7
private theorem n8815_0_0j8 : SpanFeatureComponent (atomOwner ⟨8815,by decide⟩) 134 (⟨5635037,8388608,by decide,by decide⟩ : ℚ) (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8815_0_0v (by simp) n8815_0_0t8
private theorem n8815_0_0j9 : SpanFeatureComponent (atomOwner ⟨8815,by decide⟩) 134 (⟨5635037,8388608,by decide,by decide⟩ : ℚ) (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8815_0_0v (by simp) n8815_0_0t9
private theorem n8815_0_0j4 : SpanFeatureComponent (atomOwner ⟨8815,by decide⟩) 134 (⟨5635037,8388608,by decide,by decide⟩ : ℚ) (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8815_valid endpointValue8816_valid endpointPass8815_4
private theorem n8815_0_0j10 : SpanFeatureComponent (atomOwner ⟨8815,by decide⟩) 134 (⟨5635037,8388608,by decide,by decide⟩ : ℚ) (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8815_valid endpointValue8816_valid endpointPass8815_10
theorem atomReplay8815 : Numerics.SpanFeatureBounds (atomOwner ⟨8815,by decide⟩) (atomSpan ⟨8815,by decide⟩) (atomLeft ⟨8815,by decide⟩) (atomRight ⟨8815,by decide⟩) := by
  have hs : atomSpan ⟨8815,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8815,by decide⟩ = (⟨5635037,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8815,by decide⟩ = (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8815_0_0j0
  · exact n8815_0_0j1
  · exact n8815_0_0j2
  · exact n8815_0_0j3
  · exact n8815_0_0j4
  · exact n8815_0_0j5
  · exact n8815_0_0j6
  · exact n8815_0_0j7
  · exact n8815_0_0j8
  · exact n8815_0_0j9
  · exact n8815_0_0j10
private theorem n8816_0_0j0 : SpanFeatureComponent (atomOwner ⟨8816,by decide⟩) 134 (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) (⟨95093903,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8816_0_0v (by simp) n8816_0_0t0
private theorem n8816_0_0j1 : SpanFeatureComponent (atomOwner ⟨8816,by decide⟩) 134 (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) (⟨95093903,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8816_0_0v (by simp) n8816_0_0t1
private theorem n8816_0_0j2 : SpanFeatureComponent (atomOwner ⟨8816,by decide⟩) 134 (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) (⟨95093903,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8816_0_0v (by simp) n8816_0_0t2
private theorem n8816_0_0j3 : SpanFeatureComponent (atomOwner ⟨8816,by decide⟩) 134 (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) (⟨95093903,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8816_0_0v (by simp) n8816_0_0t3
private theorem n8816_0_0j5 : SpanFeatureComponent (atomOwner ⟨8816,by decide⟩) 134 (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) (⟨95093903,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8816_0_0v (by simp) n8816_0_0t5
private theorem n8816_0_0j6 : SpanFeatureComponent (atomOwner ⟨8816,by decide⟩) 134 (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) (⟨95093903,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8816_0_0v (fun _ => activeSpan134) n8816_0_0t6
private theorem n8816_0_0j7 : SpanFeatureComponent (atomOwner ⟨8816,by decide⟩) 134 (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) (⟨95093903,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8816_0_0v (by simp) n8816_0_0t7
private theorem n8816_0_0j8 : SpanFeatureComponent (atomOwner ⟨8816,by decide⟩) 134 (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) (⟨95093903,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8816_0_0v (by simp) n8816_0_0t8
private theorem n8816_0_0j9 : SpanFeatureComponent (atomOwner ⟨8816,by decide⟩) 134 (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) (⟨95093903,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8816_0_0v (by simp) n8816_0_0t9
private theorem n8816_0_0j4 : SpanFeatureComponent (atomOwner ⟨8816,by decide⟩) 134 (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) (⟨95093903,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8816_valid endpointValue8817_valid endpointPass8816_4
private theorem n8816_0_0j10 : SpanFeatureComponent (atomOwner ⟨8816,by decide⟩) 134 (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) (⟨95093903,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8816_valid endpointValue8817_valid endpointPass8816_10
theorem atomReplay8816 : Numerics.SpanFeatureBounds (atomOwner ⟨8816,by decide⟩) (atomSpan ⟨8816,by decide⟩) (atomLeft ⟨8816,by decide⟩) (atomRight ⟨8816,by decide⟩) := by
  have hs : atomSpan ⟨8816,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8816,by decide⟩ = (⟨30429624149,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8816,by decide⟩ = (⟨95093903,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8816_0_0j0
  · exact n8816_0_0j1
  · exact n8816_0_0j2
  · exact n8816_0_0j3
  · exact n8816_0_0j4
  · exact n8816_0_0j5
  · exact n8816_0_0j6
  · exact n8816_0_0j7
  · exact n8816_0_0j8
  · exact n8816_0_0j9
  · exact n8816_0_0j10
private theorem n8817_0_0j0 : SpanFeatureComponent (atomOwner ⟨8817,by decide⟩) 134 (⟨95093903,141557760,by decide,by decide⟩ : ℚ) (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8817_0_0v (by simp) n8817_0_0t0
private theorem n8817_0_0j1 : SpanFeatureComponent (atomOwner ⟨8817,by decide⟩) 134 (⟨95093903,141557760,by decide,by decide⟩ : ℚ) (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8817_0_0v (by simp) n8817_0_0t1
private theorem n8817_0_0j2 : SpanFeatureComponent (atomOwner ⟨8817,by decide⟩) 134 (⟨95093903,141557760,by decide,by decide⟩ : ℚ) (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8817_0_0v (by simp) n8817_0_0t2
private theorem n8817_0_0j3 : SpanFeatureComponent (atomOwner ⟨8817,by decide⟩) 134 (⟨95093903,141557760,by decide,by decide⟩ : ℚ) (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8817_0_0v (by simp) n8817_0_0t3
private theorem n8817_0_0j5 : SpanFeatureComponent (atomOwner ⟨8817,by decide⟩) 134 (⟨95093903,141557760,by decide,by decide⟩ : ℚ) (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8817_0_0v (by simp) n8817_0_0t5
private theorem n8817_0_0j6 : SpanFeatureComponent (atomOwner ⟨8817,by decide⟩) 134 (⟨95093903,141557760,by decide,by decide⟩ : ℚ) (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8817_0_0v (fun _ => activeSpan134) n8817_0_0t6
private theorem n8817_0_0j7 : SpanFeatureComponent (atomOwner ⟨8817,by decide⟩) 134 (⟨95093903,141557760,by decide,by decide⟩ : ℚ) (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8817_0_0v (by simp) n8817_0_0t7
private theorem n8817_0_0j8 : SpanFeatureComponent (atomOwner ⟨8817,by decide⟩) 134 (⟨95093903,141557760,by decide,by decide⟩ : ℚ) (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8817_0_0v (by simp) n8817_0_0t8
private theorem n8817_0_0j9 : SpanFeatureComponent (atomOwner ⟨8817,by decide⟩) 134 (⟨95093903,141557760,by decide,by decide⟩ : ℚ) (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8817_0_0v (by simp) n8817_0_0t9
private theorem n8817_0_0j4 : SpanFeatureComponent (atomOwner ⟨8817,by decide⟩) 134 (⟨95093903,141557760,by decide,by decide⟩ : ℚ) (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8817_valid endpointValue8818_valid endpointPass8817_4
private theorem n8817_0_0j10 : SpanFeatureComponent (atomOwner ⟨8817,by decide⟩) 134 (⟨95093903,141557760,by decide,by decide⟩ : ℚ) (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8817_valid endpointValue8818_valid endpointPass8817_10
theorem atomReplay8817 : Numerics.SpanFeatureBounds (atomOwner ⟨8817,by decide⟩) (atomSpan ⟨8817,by decide⟩) (atomLeft ⟨8817,by decide⟩) (atomRight ⟨8817,by decide⟩) := by
  have hs : atomSpan ⟨8817,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8817,by decide⟩ = (⟨95093903,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8817,by decide⟩ = (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8817_0_0j0
  · exact n8817_0_0j1
  · exact n8817_0_0j2
  · exact n8817_0_0j3
  · exact n8817_0_0j4
  · exact n8817_0_0j5
  · exact n8817_0_0j6
  · exact n8817_0_0j7
  · exact n8817_0_0j8
  · exact n8817_0_0j9
  · exact n8817_0_0j10
private theorem n8818_0_0j0 : SpanFeatureComponent (atomOwner ⟨8818,by decide⟩) 134 (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8818_0_0v (by simp) n8818_0_0t0
private theorem n8818_0_0j1 : SpanFeatureComponent (atomOwner ⟨8818,by decide⟩) 134 (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8818_0_0v (by simp) n8818_0_0t1
private theorem n8818_0_0j2 : SpanFeatureComponent (atomOwner ⟨8818,by decide⟩) 134 (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8818_0_0v (by simp) n8818_0_0t2
private theorem n8818_0_0j3 : SpanFeatureComponent (atomOwner ⟨8818,by decide⟩) 134 (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8818_0_0v (by simp) n8818_0_0t3
private theorem n8818_0_0j5 : SpanFeatureComponent (atomOwner ⟨8818,by decide⟩) 134 (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8818_0_0v (by simp) n8818_0_0t5
private theorem n8818_0_0j6 : SpanFeatureComponent (atomOwner ⟨8818,by decide⟩) 134 (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8818_0_0v (fun _ => activeSpan134) n8818_0_0t6
private theorem n8818_0_0j7 : SpanFeatureComponent (atomOwner ⟨8818,by decide⟩) 134 (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8818_0_0v (by simp) n8818_0_0t7
private theorem n8818_0_0j8 : SpanFeatureComponent (atomOwner ⟨8818,by decide⟩) 134 (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8818_0_0v (by simp) n8818_0_0t8
private theorem n8818_0_0j9 : SpanFeatureComponent (atomOwner ⟨8818,by decide⟩) 134 (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8818_0_0v (by simp) n8818_0_0t9
private theorem n8818_0_0j4 : SpanFeatureComponent (atomOwner ⟨8818,by decide⟩) 134 (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8818_valid endpointValue8819_valid endpointPass8818_4
private theorem n8818_0_0j10 : SpanFeatureComponent (atomOwner ⟨8818,by decide⟩) 134 (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8818_valid endpointValue8819_valid endpointPass8818_10
theorem atomReplay8818 : Numerics.SpanFeatureBounds (atomOwner ⟨8818,by decide⟩) (atomSpan ⟨8818,by decide⟩) (atomLeft ⟨8818,by decide⟩) (atomRight ⟨8818,by decide⟩) := by
  have hs : atomSpan ⟨8818,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8818,by decide⟩ = (⟨1127054601,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8818,by decide⟩ = (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8818_0_0j0
  · exact n8818_0_0j1
  · exact n8818_0_0j2
  · exact n8818_0_0j3
  · exact n8818_0_0j4
  · exact n8818_0_0j5
  · exact n8818_0_0j6
  · exact n8818_0_0j7
  · exact n8818_0_0j8
  · exact n8818_0_0j9
  · exact n8818_0_0j10
private theorem n8819_0_0j0 : SpanFeatureComponent (atomOwner ⟨8819,by decide⟩) 134 (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8819_0_0v (by simp) n8819_0_0t0
private theorem n8819_0_0j1 : SpanFeatureComponent (atomOwner ⟨8819,by decide⟩) 134 (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8819_0_0v (by simp) n8819_0_0t1
private theorem n8819_0_0j2 : SpanFeatureComponent (atomOwner ⟨8819,by decide⟩) 134 (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8819_0_0v (by simp) n8819_0_0t2
private theorem n8819_0_0j3 : SpanFeatureComponent (atomOwner ⟨8819,by decide⟩) 134 (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8819_0_0v (by simp) n8819_0_0t3
private theorem n8819_0_0j5 : SpanFeatureComponent (atomOwner ⟨8819,by decide⟩) 134 (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8819_0_0v (by simp) n8819_0_0t5
private theorem n8819_0_0j6 : SpanFeatureComponent (atomOwner ⟨8819,by decide⟩) 134 (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8819_0_0v (fun _ => activeSpan134) n8819_0_0t6
private theorem n8819_0_0j7 : SpanFeatureComponent (atomOwner ⟨8819,by decide⟩) 134 (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8819_0_0v (by simp) n8819_0_0t7
private theorem n8819_0_0j8 : SpanFeatureComponent (atomOwner ⟨8819,by decide⟩) 134 (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8819_0_0v (by simp) n8819_0_0t8
private theorem n8819_0_0j9 : SpanFeatureComponent (atomOwner ⟨8819,by decide⟩) 134 (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8819_0_0v (by simp) n8819_0_0t9
private theorem n8819_0_0j4 : SpanFeatureComponent (atomOwner ⟨8819,by decide⟩) 134 (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8819_valid endpointValue8820_valid endpointPass8819_4
private theorem n8819_0_0j10 : SpanFeatureComponent (atomOwner ⟨8819,by decide⟩) 134 (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8819_valid endpointValue8820_valid endpointPass8819_10
theorem atomReplay8819 : Numerics.SpanFeatureBounds (atomOwner ⟨8819,by decide⟩) (atomSpan ⟨8819,by decide⟩) (atomLeft ⟨8819,by decide⟩) (atomRight ⟨8819,by decide⟩) := by
  have hs : atomSpan ⟨8819,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8819,by decide⟩ = (⟨3803862493,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8819,by decide⟩ = (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8819_0_0j0
  · exact n8819_0_0j1
  · exact n8819_0_0j2
  · exact n8819_0_0j3
  · exact n8819_0_0j4
  · exact n8819_0_0j5
  · exact n8819_0_0j6
  · exact n8819_0_0j7
  · exact n8819_0_0j8
  · exact n8819_0_0j9
  · exact n8819_0_0j10
private theorem n8820_0_0j0 : SpanFeatureComponent (atomOwner ⟨8820,by decide⟩) 134 (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) (⟨2201371,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8820_0_0v (by simp) n8820_0_0t0
private theorem n8820_0_0j1 : SpanFeatureComponent (atomOwner ⟨8820,by decide⟩) 134 (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) (⟨2201371,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8820_0_0v (by simp) n8820_0_0t1
private theorem n8820_0_0j2 : SpanFeatureComponent (atomOwner ⟨8820,by decide⟩) 134 (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) (⟨2201371,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8820_0_0v (by simp) n8820_0_0t2
private theorem n8820_0_0j3 : SpanFeatureComponent (atomOwner ⟨8820,by decide⟩) 134 (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) (⟨2201371,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8820_0_0v (by simp) n8820_0_0t3
private theorem n8820_0_0j5 : SpanFeatureComponent (atomOwner ⟨8820,by decide⟩) 134 (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) (⟨2201371,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8820_0_0v (by simp) n8820_0_0t5
private theorem n8820_0_0j6 : SpanFeatureComponent (atomOwner ⟨8820,by decide⟩) 134 (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) (⟨2201371,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8820_0_0v (fun _ => activeSpan134) n8820_0_0t6
private theorem n8820_0_0j7 : SpanFeatureComponent (atomOwner ⟨8820,by decide⟩) 134 (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) (⟨2201371,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8820_0_0v (by simp) n8820_0_0t7
private theorem n8820_0_0j8 : SpanFeatureComponent (atomOwner ⟨8820,by decide⟩) 134 (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) (⟨2201371,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8820_0_0v (by simp) n8820_0_0t8
private theorem n8820_0_0j9 : SpanFeatureComponent (atomOwner ⟨8820,by decide⟩) 134 (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) (⟨2201371,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8820_0_0v (by simp) n8820_0_0t9
private theorem n8820_0_0j4 : SpanFeatureComponent (atomOwner ⟨8820,by decide⟩) 134 (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) (⟨2201371,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8820_valid endpointValue8821_valid endpointPass8820_4
private theorem n8820_0_0j10 : SpanFeatureComponent (atomOwner ⟨8820,by decide⟩) 134 (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) (⟨2201371,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8820_valid endpointValue8821_valid endpointPass8820_10
theorem atomReplay8820 : Numerics.SpanFeatureBounds (atomOwner ⟨8820,by decide⟩) (atomSpan ⟨8820,by decide⟩) (atomLeft ⟨8820,by decide⟩) (atomRight ⟨8820,by decide⟩) := by
  have hs : atomSpan ⟨8820,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8820,by decide⟩ = (⟨6086265221,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8820,by decide⟩ = (⟨2201371,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8820_0_0j0
  · exact n8820_0_0j1
  · exact n8820_0_0j2
  · exact n8820_0_0j3
  · exact n8820_0_0j4
  · exact n8820_0_0j5
  · exact n8820_0_0j6
  · exact n8820_0_0j7
  · exact n8820_0_0j8
  · exact n8820_0_0j9
  · exact n8820_0_0j10
private theorem n8821_0_0j0 : SpanFeatureComponent (atomOwner ⟨8821,by decide⟩) 134 (⟨2201371,3276800,by decide,by decide⟩ : ℚ) (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8821_0_0v (by simp) n8821_0_0t0
private theorem n8821_0_0j1 : SpanFeatureComponent (atomOwner ⟨8821,by decide⟩) 134 (⟨2201371,3276800,by decide,by decide⟩ : ℚ) (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8821_0_0v (by simp) n8821_0_0t1
private theorem n8821_0_0j2 : SpanFeatureComponent (atomOwner ⟨8821,by decide⟩) 134 (⟨2201371,3276800,by decide,by decide⟩ : ℚ) (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8821_0_0v (by simp) n8821_0_0t2
private theorem n8821_0_0j3 : SpanFeatureComponent (atomOwner ⟨8821,by decide⟩) 134 (⟨2201371,3276800,by decide,by decide⟩ : ℚ) (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8821_0_0v (by simp) n8821_0_0t3
private theorem n8821_0_0j5 : SpanFeatureComponent (atomOwner ⟨8821,by decide⟩) 134 (⟨2201371,3276800,by decide,by decide⟩ : ℚ) (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8821_0_0v (by simp) n8821_0_0t5
private theorem n8821_0_0j6 : SpanFeatureComponent (atomOwner ⟨8821,by decide⟩) 134 (⟨2201371,3276800,by decide,by decide⟩ : ℚ) (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8821_0_0v (fun _ => activeSpan134) n8821_0_0t6
private theorem n8821_0_0j7 : SpanFeatureComponent (atomOwner ⟨8821,by decide⟩) 134 (⟨2201371,3276800,by decide,by decide⟩ : ℚ) (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8821_0_0v (by simp) n8821_0_0t7
private theorem n8821_0_0j8 : SpanFeatureComponent (atomOwner ⟨8821,by decide⟩) 134 (⟨2201371,3276800,by decide,by decide⟩ : ℚ) (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8821_0_0v (by simp) n8821_0_0t8
private theorem n8821_0_0j9 : SpanFeatureComponent (atomOwner ⟨8821,by decide⟩) 134 (⟨2201371,3276800,by decide,by decide⟩ : ℚ) (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8821_0_0v (by simp) n8821_0_0t9
private theorem n8821_0_0j4 : SpanFeatureComponent (atomOwner ⟨8821,by decide⟩) 134 (⟨2201371,3276800,by decide,by decide⟩ : ℚ) (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8821_valid endpointValue8822_valid endpointPass8821_4
private theorem n8821_0_0j10 : SpanFeatureComponent (atomOwner ⟨8821,by decide⟩) 134 (⟨2201371,3276800,by decide,by decide⟩ : ℚ) (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8821_valid endpointValue8822_valid endpointPass8821_10
theorem atomReplay8821 : Numerics.SpanFeatureBounds (atomOwner ⟨8821,by decide⟩) (atomSpan ⟨8821,by decide⟩) (atomLeft ⟨8821,by decide⟩) (atomRight ⟨8821,by decide⟩) := by
  have hs : atomSpan ⟨8821,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8821,by decide⟩ = (⟨2201371,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8821,by decide⟩ = (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8821_0_0j0
  · exact n8821_0_0j1
  · exact n8821_0_0j2
  · exact n8821_0_0j3
  · exact n8821_0_0j4
  · exact n8821_0_0j5
  · exact n8821_0_0j6
  · exact n8821_0_0j7
  · exact n8821_0_0j8
  · exact n8821_0_0j9
  · exact n8821_0_0j10
private theorem n8822_0_0j0 : SpanFeatureComponent (atomOwner ⟨8822,by decide⟩) 134 (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8822_0_0v (by simp) n8822_0_0t0
private theorem n8822_0_0j1 : SpanFeatureComponent (atomOwner ⟨8822,by decide⟩) 134 (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8822_0_0v (by simp) n8822_0_0t1
private theorem n8822_0_0j2 : SpanFeatureComponent (atomOwner ⟨8822,by decide⟩) 134 (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8822_0_0v (by simp) n8822_0_0t2
private theorem n8822_0_0j3 : SpanFeatureComponent (atomOwner ⟨8822,by decide⟩) 134 (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8822_0_0v (by simp) n8822_0_0t3
private theorem n8822_0_0j5 : SpanFeatureComponent (atomOwner ⟨8822,by decide⟩) 134 (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8822_0_0v (by simp) n8822_0_0t5
private theorem n8822_0_0j6 : SpanFeatureComponent (atomOwner ⟨8822,by decide⟩) 134 (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8822_0_0v (fun _ => activeSpan134) n8822_0_0t6
private theorem n8822_0_0j7 : SpanFeatureComponent (atomOwner ⟨8822,by decide⟩) 134 (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8822_0_0v (by simp) n8822_0_0t7
private theorem n8822_0_0j8 : SpanFeatureComponent (atomOwner ⟨8822,by decide⟩) 134 (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8822_0_0v (by simp) n8822_0_0t8
private theorem n8822_0_0j9 : SpanFeatureComponent (atomOwner ⟨8822,by decide⟩) 134 (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8822_0_0v (by simp) n8822_0_0t9
private theorem n8822_0_0j4 : SpanFeatureComponent (atomOwner ⟨8822,by decide⟩) 134 (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8822_valid endpointValue8823_valid endpointPass8822_4
private theorem n8822_0_0j10 : SpanFeatureComponent (atomOwner ⟨8822,by decide⟩) 134 (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8822_valid endpointValue8823_valid endpointPass8822_10
theorem atomReplay8822 : Numerics.SpanFeatureBounds (atomOwner ⟨8822,by decide⟩) (atomSpan ⟨8822,by decide⟩) (atomLeft ⟨8822,by decide⟩) (atomRight ⟨8822,by decide⟩) := by
  have hs : atomSpan ⟨8822,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8822,by decide⟩ = (⟨6086435947,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8822,by decide⟩ = (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8822_0_0j0
  · exact n8822_0_0j1
  · exact n8822_0_0j2
  · exact n8822_0_0j3
  · exact n8822_0_0j4
  · exact n8822_0_0j5
  · exact n8822_0_0j6
  · exact n8822_0_0j7
  · exact n8822_0_0j8
  · exact n8822_0_0j9
  · exact n8822_0_0j10
private theorem n8823_0_0j0 : SpanFeatureComponent (atomOwner ⟨8823,by decide⟩) 134 (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8823_0_0v (by simp) n8823_0_0t0
private theorem n8823_0_0j1 : SpanFeatureComponent (atomOwner ⟨8823,by decide⟩) 134 (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8823_0_0v (by simp) n8823_0_0t1
private theorem n8823_0_0j2 : SpanFeatureComponent (atomOwner ⟨8823,by decide⟩) 134 (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8823_0_0v (by simp) n8823_0_0t2
private theorem n8823_0_0j3 : SpanFeatureComponent (atomOwner ⟨8823,by decide⟩) 134 (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8823_0_0v (by simp) n8823_0_0t3
private theorem n8823_0_0j5 : SpanFeatureComponent (atomOwner ⟨8823,by decide⟩) 134 (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8823_0_0v (by simp) n8823_0_0t5
private theorem n8823_0_0j6 : SpanFeatureComponent (atomOwner ⟨8823,by decide⟩) 134 (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8823_0_0v (fun _ => activeSpan134) n8823_0_0t6
private theorem n8823_0_0j7 : SpanFeatureComponent (atomOwner ⟨8823,by decide⟩) 134 (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8823_0_0v (by simp) n8823_0_0t7
private theorem n8823_0_0j8 : SpanFeatureComponent (atomOwner ⟨8823,by decide⟩) 134 (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8823_0_0v (by simp) n8823_0_0t8
private theorem n8823_0_0j9 : SpanFeatureComponent (atomOwner ⟨8823,by decide⟩) 134 (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8823_0_0v (by simp) n8823_0_0t9
private theorem n8823_0_0j4 : SpanFeatureComponent (atomOwner ⟨8823,by decide⟩) 134 (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8823_valid endpointValue8824_valid endpointPass8823_4
private theorem n8823_0_0j10 : SpanFeatureComponent (atomOwner ⟨8823,by decide⟩) 134 (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8823_valid endpointValue8824_valid endpointPass8823_10
theorem atomReplay8823 : Numerics.SpanFeatureBounds (atomOwner ⟨8823,by decide⟩) (atomSpan ⟨8823,by decide⟩) (atomLeft ⟨8823,by decide⟩) (atomRight ⟨8823,by decide⟩) := by
  have hs : atomSpan ⟨8823,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8823,by decide⟩ = (⟨3804075899,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8823,by decide⟩ = (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8823_0_0j0
  · exact n8823_0_0j1
  · exact n8823_0_0j2
  · exact n8823_0_0j3
  · exact n8823_0_0j4
  · exact n8823_0_0j5
  · exact n8823_0_0j6
  · exact n8823_0_0j7
  · exact n8823_0_0j8
  · exact n8823_0_0j9
  · exact n8823_0_0j10
private theorem n8824_0_0j0 : SpanFeatureComponent (atomOwner ⟨8824,by decide⟩) 134 (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) (⟨95104573,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8824_0_0v (by simp) n8824_0_0t0
private theorem n8824_0_0j1 : SpanFeatureComponent (atomOwner ⟨8824,by decide⟩) 134 (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) (⟨95104573,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8824_0_0v (by simp) n8824_0_0t1
private theorem n8824_0_0j2 : SpanFeatureComponent (atomOwner ⟨8824,by decide⟩) 134 (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) (⟨95104573,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8824_0_0v (by simp) n8824_0_0t2
private theorem n8824_0_0j3 : SpanFeatureComponent (atomOwner ⟨8824,by decide⟩) 134 (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) (⟨95104573,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8824_0_0v (by simp) n8824_0_0t3
private theorem n8824_0_0j5 : SpanFeatureComponent (atomOwner ⟨8824,by decide⟩) 134 (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) (⟨95104573,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8824_0_0v (by simp) n8824_0_0t5
private theorem n8824_0_0j6 : SpanFeatureComponent (atomOwner ⟨8824,by decide⟩) 134 (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) (⟨95104573,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8824_0_0v (fun _ => activeSpan134) n8824_0_0t6
private theorem n8824_0_0j7 : SpanFeatureComponent (atomOwner ⟨8824,by decide⟩) 134 (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) (⟨95104573,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8824_0_0v (by simp) n8824_0_0t7
private theorem n8824_0_0j8 : SpanFeatureComponent (atomOwner ⟨8824,by decide⟩) 134 (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) (⟨95104573,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8824_0_0v (by simp) n8824_0_0t8
private theorem n8824_0_0j9 : SpanFeatureComponent (atomOwner ⟨8824,by decide⟩) 134 (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) (⟨95104573,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8824_0_0v (by simp) n8824_0_0t9
private theorem n8824_0_0j4 : SpanFeatureComponent (atomOwner ⟨8824,by decide⟩) 134 (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) (⟨95104573,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8824_valid endpointValue8825_valid endpointPass8824_4
private theorem n8824_0_0j10 : SpanFeatureComponent (atomOwner ⟨8824,by decide⟩) 134 (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) (⟨95104573,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8824_valid endpointValue8825_valid endpointPass8824_10
theorem atomReplay8824 : Numerics.SpanFeatureBounds (atomOwner ⟨8824,by decide⟩) (atomSpan ⟨8824,by decide⟩) (atomLeft ⟨8824,by decide⟩) (atomRight ⟨8824,by decide⟩) := by
  have hs : atomSpan ⟨8824,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8824,by decide⟩ = (⟨1127149447,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8824,by decide⟩ = (⟨95104573,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8824_0_0j0
  · exact n8824_0_0j1
  · exact n8824_0_0j2
  · exact n8824_0_0j3
  · exact n8824_0_0j4
  · exact n8824_0_0j5
  · exact n8824_0_0j6
  · exact n8824_0_0j7
  · exact n8824_0_0j8
  · exact n8824_0_0j9
  · exact n8824_0_0j10
private theorem n8825_0_0j0 : SpanFeatureComponent (atomOwner ⟨8825,by decide⟩) 134 (⟨95104573,141557760,by decide,by decide⟩ : ℚ) (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8825_0_0v (by simp) n8825_0_0t0
private theorem n8825_0_0j1 : SpanFeatureComponent (atomOwner ⟨8825,by decide⟩) 134 (⟨95104573,141557760,by decide,by decide⟩ : ℚ) (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8825_0_0v (by simp) n8825_0_0t1
private theorem n8825_0_0j2 : SpanFeatureComponent (atomOwner ⟨8825,by decide⟩) 134 (⟨95104573,141557760,by decide,by decide⟩ : ℚ) (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8825_0_0v (by simp) n8825_0_0t2
private theorem n8825_0_0j3 : SpanFeatureComponent (atomOwner ⟨8825,by decide⟩) 134 (⟨95104573,141557760,by decide,by decide⟩ : ℚ) (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8825_0_0v (by simp) n8825_0_0t3
private theorem n8825_0_0j5 : SpanFeatureComponent (atomOwner ⟨8825,by decide⟩) 134 (⟨95104573,141557760,by decide,by decide⟩ : ℚ) (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8825_0_0v (by simp) n8825_0_0t5
private theorem n8825_0_0j6 : SpanFeatureComponent (atomOwner ⟨8825,by decide⟩) 134 (⟨95104573,141557760,by decide,by decide⟩ : ℚ) (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8825_0_0v (fun _ => activeSpan134) n8825_0_0t6
private theorem n8825_0_0j7 : SpanFeatureComponent (atomOwner ⟨8825,by decide⟩) 134 (⟨95104573,141557760,by decide,by decide⟩ : ℚ) (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8825_0_0v (by simp) n8825_0_0t7
private theorem n8825_0_0j8 : SpanFeatureComponent (atomOwner ⟨8825,by decide⟩) 134 (⟨95104573,141557760,by decide,by decide⟩ : ℚ) (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8825_0_0v (by simp) n8825_0_0t8
private theorem n8825_0_0j9 : SpanFeatureComponent (atomOwner ⟨8825,by decide⟩) 134 (⟨95104573,141557760,by decide,by decide⟩ : ℚ) (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8825_0_0v (by simp) n8825_0_0t9
private theorem n8825_0_0j4 : SpanFeatureComponent (atomOwner ⟨8825,by decide⟩) 134 (⟨95104573,141557760,by decide,by decide⟩ : ℚ) (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8825_valid endpointValue8826_valid endpointPass8825_4
private theorem n8825_0_0j10 : SpanFeatureComponent (atomOwner ⟨8825,by decide⟩) 134 (⟨95104573,141557760,by decide,by decide⟩ : ℚ) (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8825_valid endpointValue8826_valid endpointPass8825_10
theorem atomReplay8825 : Numerics.SpanFeatureBounds (atomOwner ⟨8825,by decide⟩) (atomSpan ⟨8825,by decide⟩) (atomLeft ⟨8825,by decide⟩) (atomRight ⟨8825,by decide⟩) := by
  have hs : atomSpan ⟨8825,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8825,by decide⟩ = (⟨95104573,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8825,by decide⟩ = (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8825_0_0j0
  · exact n8825_0_0j1
  · exact n8825_0_0j2
  · exact n8825_0_0j3
  · exact n8825_0_0j4
  · exact n8825_0_0j5
  · exact n8825_0_0j6
  · exact n8825_0_0j7
  · exact n8825_0_0j8
  · exact n8825_0_0j9
  · exact n8825_0_0j10
private theorem n8826_0_0j0 : SpanFeatureComponent (atomOwner ⟨8826,by decide⟩) 134 (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) (⟨28179927,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8826_0_0v (by simp) n8826_0_0t0
private theorem n8826_0_0j1 : SpanFeatureComponent (atomOwner ⟨8826,by decide⟩) 134 (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) (⟨28179927,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8826_0_0v (by simp) n8826_0_0t1
private theorem n8826_0_0j2 : SpanFeatureComponent (atomOwner ⟨8826,by decide⟩) 134 (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) (⟨28179927,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8826_0_0v (by simp) n8826_0_0t2
private theorem n8826_0_0j3 : SpanFeatureComponent (atomOwner ⟨8826,by decide⟩) 134 (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) (⟨28179927,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8826_0_0v (by simp) n8826_0_0t3
private theorem n8826_0_0j5 : SpanFeatureComponent (atomOwner ⟨8826,by decide⟩) 134 (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) (⟨28179927,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8826_0_0v (by simp) n8826_0_0t5
private theorem n8826_0_0j6 : SpanFeatureComponent (atomOwner ⟨8826,by decide⟩) 134 (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) (⟨28179927,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8826_0_0v (fun _ => activeSpan134) n8826_0_0t6
private theorem n8826_0_0j7 : SpanFeatureComponent (atomOwner ⟨8826,by decide⟩) 134 (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) (⟨28179927,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8826_0_0v (by simp) n8826_0_0t7
private theorem n8826_0_0j8 : SpanFeatureComponent (atomOwner ⟨8826,by decide⟩) 134 (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) (⟨28179927,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8826_0_0v (by simp) n8826_0_0t8
private theorem n8826_0_0j9 : SpanFeatureComponent (atomOwner ⟨8826,by decide⟩) 134 (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) (⟨28179927,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8826_0_0v (by simp) n8826_0_0t9
private theorem n8826_0_0j4 : SpanFeatureComponent (atomOwner ⟨8826,by decide⟩) 134 (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) (⟨28179927,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8826_valid endpointValue8827_valid endpointPass8826_4
private theorem n8826_0_0j10 : SpanFeatureComponent (atomOwner ⟨8826,by decide⟩) 134 (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) (⟨28179927,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8826_valid endpointValue8827_valid endpointPass8826_10
theorem atomReplay8826 : Numerics.SpanFeatureBounds (atomOwner ⟨8826,by decide⟩) (atomSpan ⟨8826,by decide⟩) (atomLeft ⟨8826,by decide⟩) (atomRight ⟨8826,by decide⟩) := by
  have hs : atomSpan ⟨8826,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8826,by decide⟩ = (⟨30433892059,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8826,by decide⟩ = (⟨28179927,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8826_0_0j0
  · exact n8826_0_0j1
  · exact n8826_0_0j2
  · exact n8826_0_0j3
  · exact n8826_0_0j4
  · exact n8826_0_0j5
  · exact n8826_0_0j6
  · exact n8826_0_0j7
  · exact n8826_0_0j8
  · exact n8826_0_0j9
  · exact n8826_0_0j10
private theorem n8827_0_0j0 : SpanFeatureComponent (atomOwner ⟨8827,by decide⟩) 134 (⟨28179927,41943040,by decide,by decide⟩ : ℚ) (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8827_0_0v (by simp) n8827_0_0t0
private theorem n8827_0_0j1 : SpanFeatureComponent (atomOwner ⟨8827,by decide⟩) 134 (⟨28179927,41943040,by decide,by decide⟩ : ℚ) (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8827_0_0v (by simp) n8827_0_0t1
private theorem n8827_0_0j2 : SpanFeatureComponent (atomOwner ⟨8827,by decide⟩) 134 (⟨28179927,41943040,by decide,by decide⟩ : ℚ) (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8827_0_0v (by simp) n8827_0_0t2
private theorem n8827_0_0j3 : SpanFeatureComponent (atomOwner ⟨8827,by decide⟩) 134 (⟨28179927,41943040,by decide,by decide⟩ : ℚ) (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8827_0_0v (by simp) n8827_0_0t3
private theorem n8827_0_0j5 : SpanFeatureComponent (atomOwner ⟨8827,by decide⟩) 134 (⟨28179927,41943040,by decide,by decide⟩ : ℚ) (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8827_0_0v (by simp) n8827_0_0t5
private theorem n8827_0_0j6 : SpanFeatureComponent (atomOwner ⟨8827,by decide⟩) 134 (⟨28179927,41943040,by decide,by decide⟩ : ℚ) (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8827_0_0v (fun _ => activeSpan134) n8827_0_0t6
private theorem n8827_0_0j7 : SpanFeatureComponent (atomOwner ⟨8827,by decide⟩) 134 (⟨28179927,41943040,by decide,by decide⟩ : ℚ) (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8827_0_0v (by simp) n8827_0_0t7
private theorem n8827_0_0j8 : SpanFeatureComponent (atomOwner ⟨8827,by decide⟩) 134 (⟨28179927,41943040,by decide,by decide⟩ : ℚ) (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8827_0_0v (by simp) n8827_0_0t8
private theorem n8827_0_0j9 : SpanFeatureComponent (atomOwner ⟨8827,by decide⟩) 134 (⟨28179927,41943040,by decide,by decide⟩ : ℚ) (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8827_0_0v (by simp) n8827_0_0t9
private theorem n8827_0_0j4 : SpanFeatureComponent (atomOwner ⟨8827,by decide⟩) 134 (⟨28179927,41943040,by decide,by decide⟩ : ℚ) (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8827_valid endpointValue8828_valid endpointPass8827_4
private theorem n8827_0_0j10 : SpanFeatureComponent (atomOwner ⟨8827,by decide⟩) 134 (⟨28179927,41943040,by decide,by decide⟩ : ℚ) (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8827_valid endpointValue8828_valid endpointPass8827_10
theorem atomReplay8827 : Numerics.SpanFeatureBounds (atomOwner ⟨8827,by decide⟩) (atomSpan ⟨8827,by decide⟩) (atomLeft ⟨8827,by decide⟩) (atomRight ⟨8827,by decide⟩) := by
  have hs : atomSpan ⟨8827,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8827,by decide⟩ = (⟨28179927,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8827,by decide⟩ = (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8827_0_0j0
  · exact n8827_0_0j1
  · exact n8827_0_0j2
  · exact n8827_0_0j3
  · exact n8827_0_0j4
  · exact n8827_0_0j5
  · exact n8827_0_0j6
  · exact n8827_0_0j7
  · exact n8827_0_0j8
  · exact n8827_0_0j9
  · exact n8827_0_0j10
private theorem n8828_0_0j0 : SpanFeatureComponent (atomOwner ⟨8828,by decide⟩) 134 (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) (⟨116101,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8828_0_0v (by simp) n8828_0_0t0
private theorem n8828_0_0j1 : SpanFeatureComponent (atomOwner ⟨8828,by decide⟩) 134 (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) (⟨116101,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8828_0_0v (by simp) n8828_0_0t1
private theorem n8828_0_0j2 : SpanFeatureComponent (atomOwner ⟨8828,by decide⟩) 134 (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) (⟨116101,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8828_0_0v (by simp) n8828_0_0t2
private theorem n8828_0_0j3 : SpanFeatureComponent (atomOwner ⟨8828,by decide⟩) 134 (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) (⟨116101,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8828_0_0v (by simp) n8828_0_0t3
private theorem n8828_0_0j5 : SpanFeatureComponent (atomOwner ⟨8828,by decide⟩) 134 (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) (⟨116101,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8828_0_0v (by simp) n8828_0_0t5
private theorem n8828_0_0j6 : SpanFeatureComponent (atomOwner ⟨8828,by decide⟩) 134 (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) (⟨116101,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8828_0_0v (fun _ => activeSpan134) n8828_0_0t6
private theorem n8828_0_0j7 : SpanFeatureComponent (atomOwner ⟨8828,by decide⟩) 134 (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) (⟨116101,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8828_0_0v (by simp) n8828_0_0t7
private theorem n8828_0_0j8 : SpanFeatureComponent (atomOwner ⟨8828,by decide⟩) 134 (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) (⟨116101,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8828_0_0v (by simp) n8828_0_0t8
private theorem n8828_0_0j9 : SpanFeatureComponent (atomOwner ⟨8828,by decide⟩) 134 (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) (⟨116101,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8828_0_0v (by simp) n8828_0_0t9
private theorem n8828_0_0j4 : SpanFeatureComponent (atomOwner ⟨8828,by decide⟩) 134 (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) (⟨116101,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8828_valid endpointValue8829_valid endpointPass8828_4
private theorem n8828_0_0j10 : SpanFeatureComponent (atomOwner ⟨8828,by decide⟩) 134 (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) (⟨116101,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8828_valid endpointValue8829_valid endpointPass8828_10
theorem atomReplay8828 : Numerics.SpanFeatureBounds (atomOwner ⟨8828,by decide⟩) (atomSpan ⟨8828,by decide⟩) (atomLeft ⟨8828,by decide⟩) (atomRight ⟨8828,by decide⟩) := by
  have hs : atomSpan ⟨8828,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8828,by decide⟩ = (⟨30434750657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8828,by decide⟩ = (⟨116101,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8828_0_0j0
  · exact n8828_0_0j1
  · exact n8828_0_0j2
  · exact n8828_0_0j3
  · exact n8828_0_0j4
  · exact n8828_0_0j5
  · exact n8828_0_0j6
  · exact n8828_0_0j7
  · exact n8828_0_0j8
  · exact n8828_0_0j9
  · exact n8828_0_0j10
private theorem n8829_0_0j0 : SpanFeatureComponent (atomOwner ⟨8829,by decide⟩) 134 (⟨116101,172800,by decide,by decide⟩ : ℚ) (⟨225448969,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8829_0_0v (by simp) n8829_0_0t0
private theorem n8829_0_0j1 : SpanFeatureComponent (atomOwner ⟨8829,by decide⟩) 134 (⟨116101,172800,by decide,by decide⟩ : ℚ) (⟨225448969,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8829_0_0v (by simp) n8829_0_0t1
private theorem n8829_0_0j2 : SpanFeatureComponent (atomOwner ⟨8829,by decide⟩) 134 (⟨116101,172800,by decide,by decide⟩ : ℚ) (⟨225448969,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8829_0_0v (by simp) n8829_0_0t2
private theorem n8829_0_0j3 : SpanFeatureComponent (atomOwner ⟨8829,by decide⟩) 134 (⟨116101,172800,by decide,by decide⟩ : ℚ) (⟨225448969,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8829_0_0v (by simp) n8829_0_0t3
private theorem n8829_0_0j5 : SpanFeatureComponent (atomOwner ⟨8829,by decide⟩) 134 (⟨116101,172800,by decide,by decide⟩ : ℚ) (⟨225448969,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8829_0_0v (by simp) n8829_0_0t5
private theorem n8829_0_0j6 : SpanFeatureComponent (atomOwner ⟨8829,by decide⟩) 134 (⟨116101,172800,by decide,by decide⟩ : ℚ) (⟨225448969,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8829_0_0v (fun _ => activeSpan134) n8829_0_0t6
private theorem n8829_0_0j7 : SpanFeatureComponent (atomOwner ⟨8829,by decide⟩) 134 (⟨116101,172800,by decide,by decide⟩ : ℚ) (⟨225448969,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8829_0_0v (by simp) n8829_0_0t7
private theorem n8829_0_0j8 : SpanFeatureComponent (atomOwner ⟨8829,by decide⟩) 134 (⟨116101,172800,by decide,by decide⟩ : ℚ) (⟨225448969,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8829_0_0v (by simp) n8829_0_0t8
private theorem n8829_0_0j9 : SpanFeatureComponent (atomOwner ⟨8829,by decide⟩) 134 (⟨116101,172800,by decide,by decide⟩ : ℚ) (⟨225448969,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8829_0_0v (by simp) n8829_0_0t9
private theorem n8829_0_0j4 : SpanFeatureComponent (atomOwner ⟨8829,by decide⟩) 134 (⟨116101,172800,by decide,by decide⟩ : ℚ) (⟨225448969,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8829_valid endpointValue8830_valid endpointPass8829_4
private theorem n8829_0_0j10 : SpanFeatureComponent (atomOwner ⟨8829,by decide⟩) 134 (⟨116101,172800,by decide,by decide⟩ : ℚ) (⟨225448969,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8829_valid endpointValue8830_valid endpointPass8829_10
theorem atomReplay8829 : Numerics.SpanFeatureBounds (atomOwner ⟨8829,by decide⟩) (atomSpan ⟨8829,by decide⟩) (atomLeft ⟨8829,by decide⟩) (atomRight ⟨8829,by decide⟩) := by
  have hs : atomSpan ⟨8829,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8829,by decide⟩ = (⟨116101,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8829,by decide⟩ = (⟨225448969,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8829_0_0j0
  · exact n8829_0_0j1
  · exact n8829_0_0j2
  · exact n8829_0_0j3
  · exact n8829_0_0j4
  · exact n8829_0_0j5
  · exact n8829_0_0j6
  · exact n8829_0_0j7
  · exact n8829_0_0j8
  · exact n8829_0_0j9
  · exact n8829_0_0j10
private theorem n8830_0_0j0 : SpanFeatureComponent (atomOwner ⟨8830,by decide⟩) 134 (⟨225448969,335544320,by decide,by decide⟩ : ℚ) (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8830_0_0v (by simp) n8830_0_0t0
private theorem n8830_0_0j1 : SpanFeatureComponent (atomOwner ⟨8830,by decide⟩) 134 (⟨225448969,335544320,by decide,by decide⟩ : ℚ) (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8830_0_0v (by simp) n8830_0_0t1
private theorem n8830_0_0j2 : SpanFeatureComponent (atomOwner ⟨8830,by decide⟩) 134 (⟨225448969,335544320,by decide,by decide⟩ : ℚ) (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8830_0_0v (by simp) n8830_0_0t2
private theorem n8830_0_0j3 : SpanFeatureComponent (atomOwner ⟨8830,by decide⟩) 134 (⟨225448969,335544320,by decide,by decide⟩ : ℚ) (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8830_0_0v (by simp) n8830_0_0t3
private theorem n8830_0_0j5 : SpanFeatureComponent (atomOwner ⟨8830,by decide⟩) 134 (⟨225448969,335544320,by decide,by decide⟩ : ℚ) (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8830_0_0v (by simp) n8830_0_0t5
private theorem n8830_0_0j6 : SpanFeatureComponent (atomOwner ⟨8830,by decide⟩) 134 (⟨225448969,335544320,by decide,by decide⟩ : ℚ) (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8830_0_0v (fun _ => activeSpan134) n8830_0_0t6
private theorem n8830_0_0j7 : SpanFeatureComponent (atomOwner ⟨8830,by decide⟩) 134 (⟨225448969,335544320,by decide,by decide⟩ : ℚ) (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8830_0_0v (by simp) n8830_0_0t7
private theorem n8830_0_0j8 : SpanFeatureComponent (atomOwner ⟨8830,by decide⟩) 134 (⟨225448969,335544320,by decide,by decide⟩ : ℚ) (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8830_0_0v (by simp) n8830_0_0t8
private theorem n8830_0_0j9 : SpanFeatureComponent (atomOwner ⟨8830,by decide⟩) 134 (⟨225448969,335544320,by decide,by decide⟩ : ℚ) (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8830_0_0v (by simp) n8830_0_0t9
private theorem n8830_0_0j4 : SpanFeatureComponent (atomOwner ⟨8830,by decide⟩) 134 (⟨225448969,335544320,by decide,by decide⟩ : ℚ) (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8830_valid endpointValue8831_valid endpointPass8830_4
private theorem n8830_0_0j10 : SpanFeatureComponent (atomOwner ⟨8830,by decide⟩) 134 (⟨225448969,335544320,by decide,by decide⟩ : ℚ) (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8830_valid endpointValue8831_valid endpointPass8830_10
theorem atomReplay8830 : Numerics.SpanFeatureBounds (atomOwner ⟨8830,by decide⟩) (atomSpan ⟨8830,by decide⟩) (atomLeft ⟨8830,by decide⟩) (atomRight ⟨8830,by decide⟩) := by
  have hs : atomSpan ⟨8830,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8830,by decide⟩ = (⟨225448969,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8830,by decide⟩ = (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8830_0_0j0
  · exact n8830_0_0j1
  · exact n8830_0_0j2
  · exact n8830_0_0j3
  · exact n8830_0_0j4
  · exact n8830_0_0j5
  · exact n8830_0_0j6
  · exact n8830_0_0j7
  · exact n8830_0_0j8
  · exact n8830_0_0j9
  · exact n8830_0_0j10
private theorem n8831_0_0j0 : SpanFeatureComponent (atomOwner ⟨8831,by decide⟩) 134 (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8831_0_0v (by simp) n8831_0_0t0
private theorem n8831_0_0j1 : SpanFeatureComponent (atomOwner ⟨8831,by decide⟩) 134 (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8831_0_0v (by simp) n8831_0_0t1
private theorem n8831_0_0j2 : SpanFeatureComponent (atomOwner ⟨8831,by decide⟩) 134 (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8831_0_0v (by simp) n8831_0_0t2
private theorem n8831_0_0j3 : SpanFeatureComponent (atomOwner ⟨8831,by decide⟩) 134 (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8831_0_0v (by simp) n8831_0_0t3
private theorem n8831_0_0j5 : SpanFeatureComponent (atomOwner ⟨8831,by decide⟩) 134 (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8831_0_0v (by simp) n8831_0_0t5
private theorem n8831_0_0j6 : SpanFeatureComponent (atomOwner ⟨8831,by decide⟩) 134 (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8831_0_0v (fun _ => activeSpan134) n8831_0_0t6
private theorem n8831_0_0j7 : SpanFeatureComponent (atomOwner ⟨8831,by decide⟩) 134 (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8831_0_0v (by simp) n8831_0_0t7
private theorem n8831_0_0j8 : SpanFeatureComponent (atomOwner ⟨8831,by decide⟩) 134 (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8831_0_0v (by simp) n8831_0_0t8
private theorem n8831_0_0j9 : SpanFeatureComponent (atomOwner ⟨8831,by decide⟩) 134 (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8831_0_0v (by simp) n8831_0_0t9
private theorem n8831_0_0j4 : SpanFeatureComponent (atomOwner ⟨8831,by decide⟩) 134 (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8831_valid endpointValue8832_valid endpointPass8831_4
private theorem n8831_0_0j10 : SpanFeatureComponent (atomOwner ⟨8831,by decide⟩) 134 (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8831_valid endpointValue8832_valid endpointPass8831_10
theorem atomReplay8831 : Numerics.SpanFeatureBounds (atomOwner ⟨8831,by decide⟩) (atomSpan ⟨8831,by decide⟩) (atomLeft ⟨8831,by decide⟩) (atomRight ⟨8831,by decide⟩) := by
  have hs : atomSpan ⟨8831,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8831,by decide⟩ = (⟨3804505183,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8831,by decide⟩ = (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8831_0_0j0
  · exact n8831_0_0j1
  · exact n8831_0_0j2
  · exact n8831_0_0j3
  · exact n8831_0_0j4
  · exact n8831_0_0j5
  · exact n8831_0_0j6
  · exact n8831_0_0j7
  · exact n8831_0_0j8
  · exact n8831_0_0j9
  · exact n8831_0_0j10

theorem replayPart275 : CoversIndices AtomReplayed 8800 8832 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8800 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8800
  · intro h
    exact atomReplay8801
  · intro h
    exact atomReplay8802
  · intro h
    exact atomReplay8803
  · intro h
    exact atomReplay8804
  · intro h
    exact atomReplay8805
  · intro h
    exact atomReplay8806
  · intro h
    exact atomReplay8807
  · intro h
    exact atomReplay8808
  · intro h
    exact atomReplay8809
  · intro h
    exact atomReplay8810
  · intro h
    exact atomReplay8811
  · intro h
    exact atomReplay8812
  · intro h
    exact atomReplay8813
  · intro h
    exact atomReplay8814
  · intro h
    exact atomReplay8815
  · intro h
    exact atomReplay8816
  · intro h
    exact atomReplay8817
  · intro h
    exact atomReplay8818
  · intro h
    exact atomReplay8819
  · intro h
    exact atomReplay8820
  · intro h
    exact atomReplay8821
  · intro h
    exact atomReplay8822
  · intro h
    exact atomReplay8823
  · intro h
    exact atomReplay8824
  · intro h
    exact atomReplay8825
  · intro h
    exact atomReplay8826
  · intro h
    exact atomReplay8827
  · intro h
    exact atomReplay8828
  · intro h
    exact atomReplay8829
  · intro h
    exact atomReplay8830
  · intro h
    exact atomReplay8831
end Frankl.CertificateFeature
