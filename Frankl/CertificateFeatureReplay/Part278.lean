import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part278
import Frankl.CertificateFeatureReplay.Part276
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8896_0_0j0 : SpanFeatureComponent (atomOwner ⟨8896,by decide⟩) 134 (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) (⟨95203123,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8896_0_0v (by simp) n8896_0_0t0
private theorem n8896_0_0j1 : SpanFeatureComponent (atomOwner ⟨8896,by decide⟩) 134 (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) (⟨95203123,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8896_0_0v (by simp) n8896_0_0t1
private theorem n8896_0_0j2 : SpanFeatureComponent (atomOwner ⟨8896,by decide⟩) 134 (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) (⟨95203123,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8896_0_0v (by simp) n8896_0_0t2
private theorem n8896_0_0j3 : SpanFeatureComponent (atomOwner ⟨8896,by decide⟩) 134 (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) (⟨95203123,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8896_0_0v (by simp) n8896_0_0t3
private theorem n8896_0_0j5 : SpanFeatureComponent (atomOwner ⟨8896,by decide⟩) 134 (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) (⟨95203123,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8896_0_0v (by simp) n8896_0_0t5
private theorem n8896_0_0j6 : SpanFeatureComponent (atomOwner ⟨8896,by decide⟩) 134 (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) (⟨95203123,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8896_0_0v (fun _ => activeSpan134) n8896_0_0t6
private theorem n8896_0_0j7 : SpanFeatureComponent (atomOwner ⟨8896,by decide⟩) 134 (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) (⟨95203123,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8896_0_0v (by simp) n8896_0_0t7
private theorem n8896_0_0j8 : SpanFeatureComponent (atomOwner ⟨8896,by decide⟩) 134 (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) (⟨95203123,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8896_0_0v (by simp) n8896_0_0t8
private theorem n8896_0_0j9 : SpanFeatureComponent (atomOwner ⟨8896,by decide⟩) 134 (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) (⟨95203123,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8896_0_0v (by simp) n8896_0_0t9
private theorem n8896_0_0j4 : SpanFeatureComponent (atomOwner ⟨8896,by decide⟩) 134 (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) (⟨95203123,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8896_valid endpointValue8897_valid endpointPass8896_4
private theorem n8896_0_0j10 : SpanFeatureComponent (atomOwner ⟨8896,by decide⟩) 134 (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) (⟨95203123,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8896_valid endpointValue8897_valid endpointPass8896_10
theorem atomReplay8896 : Numerics.SpanFeatureBounds (atomOwner ⟨8896,by decide⟩) (atomSpan ⟨8896,by decide⟩) (atomLeft ⟨8896,by decide⟩) (atomRight ⟨8896,by decide⟩) := by
  have hs : atomSpan ⟨8896,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8896,by decide⟩ = (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8896,by decide⟩ = (⟨95203123,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8896_0_0j0
  · exact n8896_0_0j1
  · exact n8896_0_0j2
  · exact n8896_0_0j3
  · exact n8896_0_0j4
  · exact n8896_0_0j5
  · exact n8896_0_0j6
  · exact n8896_0_0j7
  · exact n8896_0_0j8
  · exact n8896_0_0j9
  · exact n8896_0_0j10
private theorem n8897_0_0j0 : SpanFeatureComponent (atomOwner ⟨8897,by decide⟩) 134 (⟨95203123,141557760,by decide,by decide⟩ : ℚ) (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8897_0_0v (by simp) n8897_0_0t0
private theorem n8897_0_0j1 : SpanFeatureComponent (atomOwner ⟨8897,by decide⟩) 134 (⟨95203123,141557760,by decide,by decide⟩ : ℚ) (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8897_0_0v (by simp) n8897_0_0t1
private theorem n8897_0_0j2 : SpanFeatureComponent (atomOwner ⟨8897,by decide⟩) 134 (⟨95203123,141557760,by decide,by decide⟩ : ℚ) (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8897_0_0v (by simp) n8897_0_0t2
private theorem n8897_0_0j3 : SpanFeatureComponent (atomOwner ⟨8897,by decide⟩) 134 (⟨95203123,141557760,by decide,by decide⟩ : ℚ) (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8897_0_0v (by simp) n8897_0_0t3
private theorem n8897_0_0j5 : SpanFeatureComponent (atomOwner ⟨8897,by decide⟩) 134 (⟨95203123,141557760,by decide,by decide⟩ : ℚ) (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8897_0_0v (by simp) n8897_0_0t5
private theorem n8897_0_0j6 : SpanFeatureComponent (atomOwner ⟨8897,by decide⟩) 134 (⟨95203123,141557760,by decide,by decide⟩ : ℚ) (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8897_0_0v (fun _ => activeSpan134) n8897_0_0t6
private theorem n8897_0_0j7 : SpanFeatureComponent (atomOwner ⟨8897,by decide⟩) 134 (⟨95203123,141557760,by decide,by decide⟩ : ℚ) (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8897_0_0v (by simp) n8897_0_0t7
private theorem n8897_0_0j8 : SpanFeatureComponent (atomOwner ⟨8897,by decide⟩) 134 (⟨95203123,141557760,by decide,by decide⟩ : ℚ) (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8897_0_0v (by simp) n8897_0_0t8
private theorem n8897_0_0j9 : SpanFeatureComponent (atomOwner ⟨8897,by decide⟩) 134 (⟨95203123,141557760,by decide,by decide⟩ : ℚ) (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8897_0_0v (by simp) n8897_0_0t9
private theorem n8897_0_0j4 : SpanFeatureComponent (atomOwner ⟨8897,by decide⟩) 134 (⟨95203123,141557760,by decide,by decide⟩ : ℚ) (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8897_valid endpointValue8898_valid endpointPass8897_4
private theorem n8897_0_0j10 : SpanFeatureComponent (atomOwner ⟨8897,by decide⟩) 134 (⟨95203123,141557760,by decide,by decide⟩ : ℚ) (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8897_valid endpointValue8898_valid endpointPass8897_10
theorem atomReplay8897 : Numerics.SpanFeatureBounds (atomOwner ⟨8897,by decide⟩) (atomSpan ⟨8897,by decide⟩) (atomLeft ⟨8897,by decide⟩) (atomRight ⟨8897,by decide⟩) := by
  have hs : atomSpan ⟨8897,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8897,by decide⟩ = (⟨95203123,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8897,by decide⟩ = (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8897_0_0j0
  · exact n8897_0_0j1
  · exact n8897_0_0j2
  · exact n8897_0_0j3
  · exact n8897_0_0j4
  · exact n8897_0_0j5
  · exact n8897_0_0j6
  · exact n8897_0_0j7
  · exact n8897_0_0j8
  · exact n8897_0_0j9
  · exact n8897_0_0j10
private theorem n8898_0_0j0 : SpanFeatureComponent (atomOwner ⟨8898,by decide⟩) 134 (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) (⟨141045759,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8898_0_0v (by simp) n8898_0_0t0
private theorem n8898_0_0j1 : SpanFeatureComponent (atomOwner ⟨8898,by decide⟩) 134 (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) (⟨141045759,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8898_0_0v (by simp) n8898_0_0t1
private theorem n8898_0_0j2 : SpanFeatureComponent (atomOwner ⟨8898,by decide⟩) 134 (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) (⟨141045759,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8898_0_0v (by simp) n8898_0_0t2
private theorem n8898_0_0j3 : SpanFeatureComponent (atomOwner ⟨8898,by decide⟩) 134 (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) (⟨141045759,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8898_0_0v (by simp) n8898_0_0t3
private theorem n8898_0_0j5 : SpanFeatureComponent (atomOwner ⟨8898,by decide⟩) 134 (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) (⟨141045759,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8898_0_0v (by simp) n8898_0_0t5
private theorem n8898_0_0j6 : SpanFeatureComponent (atomOwner ⟨8898,by decide⟩) 134 (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) (⟨141045759,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8898_0_0v (fun _ => activeSpan134) n8898_0_0t6
private theorem n8898_0_0j7 : SpanFeatureComponent (atomOwner ⟨8898,by decide⟩) 134 (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) (⟨141045759,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8898_0_0v (by simp) n8898_0_0t7
private theorem n8898_0_0j8 : SpanFeatureComponent (atomOwner ⟨8898,by decide⟩) 134 (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) (⟨141045759,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8898_0_0v (by simp) n8898_0_0t8
private theorem n8898_0_0j9 : SpanFeatureComponent (atomOwner ⟨8898,by decide⟩) 134 (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) (⟨141045759,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8898_0_0v (by simp) n8898_0_0t9
private theorem n8898_0_0j4 : SpanFeatureComponent (atomOwner ⟨8898,by decide⟩) 134 (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) (⟨141045759,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8898_valid endpointValue8899_valid endpointPass8898_4
private theorem n8898_0_0j10 : SpanFeatureComponent (atomOwner ⟨8898,by decide⟩) 134 (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) (⟨141045759,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8898_valid endpointValue8899_valid endpointPass8898_10
theorem atomReplay8898 : Numerics.SpanFeatureBounds (atomOwner ⟨8898,by decide⟩) (atomSpan ⟨8898,by decide⟩) (atomLeft ⟨8898,by decide⟩) (atomRight ⟨8898,by decide⟩) := by
  have hs : atomSpan ⟨8898,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8898,by decide⟩ = (⟨30465441667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8898,by decide⟩ = (⟨141045759,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8898_0_0j0
  · exact n8898_0_0j1
  · exact n8898_0_0j2
  · exact n8898_0_0j3
  · exact n8898_0_0j4
  · exact n8898_0_0j5
  · exact n8898_0_0j6
  · exact n8898_0_0j7
  · exact n8898_0_0j8
  · exact n8898_0_0j9
  · exact n8898_0_0j10
private theorem n8899_0_0j0 : SpanFeatureComponent (atomOwner ⟨8899,by decide⟩) 134 (⟨141045759,209715200,by decide,by decide⟩ : ℚ) (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8899_0_0v (by simp) n8899_0_0t0
private theorem n8899_0_0j1 : SpanFeatureComponent (atomOwner ⟨8899,by decide⟩) 134 (⟨141045759,209715200,by decide,by decide⟩ : ℚ) (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8899_0_0v (by simp) n8899_0_0t1
private theorem n8899_0_0j2 : SpanFeatureComponent (atomOwner ⟨8899,by decide⟩) 134 (⟨141045759,209715200,by decide,by decide⟩ : ℚ) (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8899_0_0v (by simp) n8899_0_0t2
private theorem n8899_0_0j3 : SpanFeatureComponent (atomOwner ⟨8899,by decide⟩) 134 (⟨141045759,209715200,by decide,by decide⟩ : ℚ) (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8899_0_0v (by simp) n8899_0_0t3
private theorem n8899_0_0j5 : SpanFeatureComponent (atomOwner ⟨8899,by decide⟩) 134 (⟨141045759,209715200,by decide,by decide⟩ : ℚ) (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8899_0_0v (by simp) n8899_0_0t5
private theorem n8899_0_0j6 : SpanFeatureComponent (atomOwner ⟨8899,by decide⟩) 134 (⟨141045759,209715200,by decide,by decide⟩ : ℚ) (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8899_0_0v (fun _ => activeSpan134) n8899_0_0t6
private theorem n8899_0_0j7 : SpanFeatureComponent (atomOwner ⟨8899,by decide⟩) 134 (⟨141045759,209715200,by decide,by decide⟩ : ℚ) (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8899_0_0v (by simp) n8899_0_0t7
private theorem n8899_0_0j8 : SpanFeatureComponent (atomOwner ⟨8899,by decide⟩) 134 (⟨141045759,209715200,by decide,by decide⟩ : ℚ) (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8899_0_0v (by simp) n8899_0_0t8
private theorem n8899_0_0j9 : SpanFeatureComponent (atomOwner ⟨8899,by decide⟩) 134 (⟨141045759,209715200,by decide,by decide⟩ : ℚ) (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8899_0_0v (by simp) n8899_0_0t9
private theorem n8899_0_0j4 : SpanFeatureComponent (atomOwner ⟨8899,by decide⟩) 134 (⟨141045759,209715200,by decide,by decide⟩ : ℚ) (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8899_valid endpointValue8900_valid endpointPass8899_4
private theorem n8899_0_0j10 : SpanFeatureComponent (atomOwner ⟨8899,by decide⟩) 134 (⟨141045759,209715200,by decide,by decide⟩ : ℚ) (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8899_valid endpointValue8900_valid endpointPass8899_10
theorem atomReplay8899 : Numerics.SpanFeatureBounds (atomOwner ⟨8899,by decide⟩) (atomSpan ⟨8899,by decide⟩) (atomLeft ⟨8899,by decide⟩) (atomRight ⟨8899,by decide⟩) := by
  have hs : atomSpan ⟨8899,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8899,by decide⟩ = (⟨141045759,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8899,by decide⟩ = (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8899_0_0j0
  · exact n8899_0_0j1
  · exact n8899_0_0j2
  · exact n8899_0_0j3
  · exact n8899_0_0j4
  · exact n8899_0_0j5
  · exact n8899_0_0j6
  · exact n8899_0_0j7
  · exact n8899_0_0j8
  · exact n8899_0_0j9
  · exact n8899_0_0j10
private theorem n8900_0_0j0 : SpanFeatureComponent (atomOwner ⟨8900,by decide⟩) 134 (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) (⟨59505407,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8900_0_0v (by simp) n8900_0_0t0
private theorem n8900_0_0j1 : SpanFeatureComponent (atomOwner ⟨8900,by decide⟩) 134 (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) (⟨59505407,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8900_0_0v (by simp) n8900_0_0t1
private theorem n8900_0_0j2 : SpanFeatureComponent (atomOwner ⟨8900,by decide⟩) 134 (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) (⟨59505407,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8900_0_0v (by simp) n8900_0_0t2
private theorem n8900_0_0j3 : SpanFeatureComponent (atomOwner ⟨8900,by decide⟩) 134 (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) (⟨59505407,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8900_0_0v (by simp) n8900_0_0t3
private theorem n8900_0_0j5 : SpanFeatureComponent (atomOwner ⟨8900,by decide⟩) 134 (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) (⟨59505407,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8900_0_0v (by simp) n8900_0_0t5
private theorem n8900_0_0j6 : SpanFeatureComponent (atomOwner ⟨8900,by decide⟩) 134 (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) (⟨59505407,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8900_0_0v (fun _ => activeSpan134) n8900_0_0t6
private theorem n8900_0_0j7 : SpanFeatureComponent (atomOwner ⟨8900,by decide⟩) 134 (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) (⟨59505407,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8900_0_0v (by simp) n8900_0_0t7
private theorem n8900_0_0j8 : SpanFeatureComponent (atomOwner ⟨8900,by decide⟩) 134 (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) (⟨59505407,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8900_0_0v (by simp) n8900_0_0t8
private theorem n8900_0_0j9 : SpanFeatureComponent (atomOwner ⟨8900,by decide⟩) 134 (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) (⟨59505407,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8900_0_0v (by simp) n8900_0_0t9
private theorem n8900_0_0j4 : SpanFeatureComponent (atomOwner ⟨8900,by decide⟩) 134 (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) (⟨59505407,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8900_valid endpointValue8901_valid endpointPass8900_4
private theorem n8900_0_0j10 : SpanFeatureComponent (atomOwner ⟨8900,by decide⟩) 134 (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) (⟨59505407,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8900_valid endpointValue8901_valid endpointPass8900_10
theorem atomReplay8900 : Numerics.SpanFeatureBounds (atomOwner ⟨8900,by decide⟩) (atomSpan ⟨8900,by decide⟩) (atomLeft ⟨8900,by decide⟩) (atomRight ⟨8900,by decide⟩) := by
  have hs : atomSpan ⟨8900,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8900,by decide⟩ = (⟨6093265237,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8900,by decide⟩ = (⟨59505407,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8900_0_0j0
  · exact n8900_0_0j1
  · exact n8900_0_0j2
  · exact n8900_0_0j3
  · exact n8900_0_0j4
  · exact n8900_0_0j5
  · exact n8900_0_0j6
  · exact n8900_0_0j7
  · exact n8900_0_0j8
  · exact n8900_0_0j9
  · exact n8900_0_0j10
private theorem n8901_0_0j0 : SpanFeatureComponent (atomOwner ⟨8901,by decide⟩) 134 (⟨59505407,88473600,by decide,by decide⟩ : ℚ) (⟨225683041,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8901_0_0v (by simp) n8901_0_0t0
private theorem n8901_0_0j1 : SpanFeatureComponent (atomOwner ⟨8901,by decide⟩) 134 (⟨59505407,88473600,by decide,by decide⟩ : ℚ) (⟨225683041,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8901_0_0v (by simp) n8901_0_0t1
private theorem n8901_0_0j2 : SpanFeatureComponent (atomOwner ⟨8901,by decide⟩) 134 (⟨59505407,88473600,by decide,by decide⟩ : ℚ) (⟨225683041,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8901_0_0v (by simp) n8901_0_0t2
private theorem n8901_0_0j3 : SpanFeatureComponent (atomOwner ⟨8901,by decide⟩) 134 (⟨59505407,88473600,by decide,by decide⟩ : ℚ) (⟨225683041,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8901_0_0v (by simp) n8901_0_0t3
private theorem n8901_0_0j5 : SpanFeatureComponent (atomOwner ⟨8901,by decide⟩) 134 (⟨59505407,88473600,by decide,by decide⟩ : ℚ) (⟨225683041,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8901_0_0v (by simp) n8901_0_0t5
private theorem n8901_0_0j6 : SpanFeatureComponent (atomOwner ⟨8901,by decide⟩) 134 (⟨59505407,88473600,by decide,by decide⟩ : ℚ) (⟨225683041,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8901_0_0v (fun _ => activeSpan134) n8901_0_0t6
private theorem n8901_0_0j7 : SpanFeatureComponent (atomOwner ⟨8901,by decide⟩) 134 (⟨59505407,88473600,by decide,by decide⟩ : ℚ) (⟨225683041,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8901_0_0v (by simp) n8901_0_0t7
private theorem n8901_0_0j8 : SpanFeatureComponent (atomOwner ⟨8901,by decide⟩) 134 (⟨59505407,88473600,by decide,by decide⟩ : ℚ) (⟨225683041,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8901_0_0v (by simp) n8901_0_0t8
private theorem n8901_0_0j9 : SpanFeatureComponent (atomOwner ⟨8901,by decide⟩) 134 (⟨59505407,88473600,by decide,by decide⟩ : ℚ) (⟨225683041,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8901_0_0v (by simp) n8901_0_0t9
private theorem n8901_0_0j4 : SpanFeatureComponent (atomOwner ⟨8901,by decide⟩) 134 (⟨59505407,88473600,by decide,by decide⟩ : ℚ) (⟨225683041,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8901_valid endpointValue8902_valid endpointPass8901_4
private theorem n8901_0_0j10 : SpanFeatureComponent (atomOwner ⟨8901,by decide⟩) 134 (⟨59505407,88473600,by decide,by decide⟩ : ℚ) (⟨225683041,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8901_valid endpointValue8902_valid endpointPass8901_10
theorem atomReplay8901 : Numerics.SpanFeatureBounds (atomOwner ⟨8901,by decide⟩) (atomSpan ⟨8901,by decide⟩) (atomLeft ⟨8901,by decide⟩) (atomRight ⟨8901,by decide⟩) := by
  have hs : atomSpan ⟨8901,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8901,by decide⟩ = (⟨59505407,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8901,by decide⟩ = (⟨225683041,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8901_0_0j0
  · exact n8901_0_0j1
  · exact n8901_0_0j2
  · exact n8901_0_0j3
  · exact n8901_0_0j4
  · exact n8901_0_0j5
  · exact n8901_0_0j6
  · exact n8901_0_0j7
  · exact n8901_0_0j8
  · exact n8901_0_0j9
  · exact n8901_0_0j10
private theorem n8902_0_0j0 : SpanFeatureComponent (atomOwner ⟨8902,by decide⟩) 134 (⟨225683041,335544320,by decide,by decide⟩ : ℚ) (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8902_0_0v (by simp) n8902_0_0t0
private theorem n8902_0_0j1 : SpanFeatureComponent (atomOwner ⟨8902,by decide⟩) 134 (⟨225683041,335544320,by decide,by decide⟩ : ℚ) (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8902_0_0v (by simp) n8902_0_0t1
private theorem n8902_0_0j2 : SpanFeatureComponent (atomOwner ⟨8902,by decide⟩) 134 (⟨225683041,335544320,by decide,by decide⟩ : ℚ) (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8902_0_0v (by simp) n8902_0_0t2
private theorem n8902_0_0j3 : SpanFeatureComponent (atomOwner ⟨8902,by decide⟩) 134 (⟨225683041,335544320,by decide,by decide⟩ : ℚ) (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8902_0_0v (by simp) n8902_0_0t3
private theorem n8902_0_0j5 : SpanFeatureComponent (atomOwner ⟨8902,by decide⟩) 134 (⟨225683041,335544320,by decide,by decide⟩ : ℚ) (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8902_0_0v (by simp) n8902_0_0t5
private theorem n8902_0_0j6 : SpanFeatureComponent (atomOwner ⟨8902,by decide⟩) 134 (⟨225683041,335544320,by decide,by decide⟩ : ℚ) (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8902_0_0v (fun _ => activeSpan134) n8902_0_0t6
private theorem n8902_0_0j7 : SpanFeatureComponent (atomOwner ⟨8902,by decide⟩) 134 (⟨225683041,335544320,by decide,by decide⟩ : ℚ) (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8902_0_0v (by simp) n8902_0_0t7
private theorem n8902_0_0j8 : SpanFeatureComponent (atomOwner ⟨8902,by decide⟩) 134 (⟨225683041,335544320,by decide,by decide⟩ : ℚ) (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8902_0_0v (by simp) n8902_0_0t8
private theorem n8902_0_0j9 : SpanFeatureComponent (atomOwner ⟨8902,by decide⟩) 134 (⟨225683041,335544320,by decide,by decide⟩ : ℚ) (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8902_0_0v (by simp) n8902_0_0t9
private theorem n8902_0_0j4 : SpanFeatureComponent (atomOwner ⟨8902,by decide⟩) 134 (⟨225683041,335544320,by decide,by decide⟩ : ℚ) (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8902_valid endpointValue8903_valid endpointPass8902_4
private theorem n8902_0_0j10 : SpanFeatureComponent (atomOwner ⟨8902,by decide⟩) 134 (⟨225683041,335544320,by decide,by decide⟩ : ℚ) (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8902_valid endpointValue8903_valid endpointPass8902_10
theorem atomReplay8902 : Numerics.SpanFeatureBounds (atomOwner ⟨8902,by decide⟩) (atomSpan ⟨8902,by decide⟩) (atomLeft ⟨8902,by decide⟩) (atomRight ⟨8902,by decide⟩) := by
  have hs : atomSpan ⟨8902,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8902,by decide⟩ = (⟨225683041,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8902,by decide⟩ = (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8902_0_0j0
  · exact n8902_0_0j1
  · exact n8902_0_0j2
  · exact n8902_0_0j3
  · exact n8902_0_0j4
  · exact n8902_0_0j5
  · exact n8902_0_0j6
  · exact n8902_0_0j7
  · exact n8902_0_0j8
  · exact n8902_0_0j9
  · exact n8902_0_0j10
private theorem n8903_0_0j0 : SpanFeatureComponent (atomOwner ⟨8903,by decide⟩) 134 (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8903_0_0v (by simp) n8903_0_0t0
private theorem n8903_0_0j1 : SpanFeatureComponent (atomOwner ⟨8903,by decide⟩) 134 (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8903_0_0v (by simp) n8903_0_0t1
private theorem n8903_0_0j2 : SpanFeatureComponent (atomOwner ⟨8903,by decide⟩) 134 (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8903_0_0v (by simp) n8903_0_0t2
private theorem n8903_0_0j3 : SpanFeatureComponent (atomOwner ⟨8903,by decide⟩) 134 (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8903_0_0v (by simp) n8903_0_0t3
private theorem n8903_0_0j5 : SpanFeatureComponent (atomOwner ⟨8903,by decide⟩) 134 (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8903_0_0v (by simp) n8903_0_0t5
private theorem n8903_0_0j6 : SpanFeatureComponent (atomOwner ⟨8903,by decide⟩) 134 (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8903_0_0v (fun _ => activeSpan134) n8903_0_0t6
private theorem n8903_0_0j7 : SpanFeatureComponent (atomOwner ⟨8903,by decide⟩) 134 (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8903_0_0v (by simp) n8903_0_0t7
private theorem n8903_0_0j8 : SpanFeatureComponent (atomOwner ⟨8903,by decide⟩) 134 (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8903_0_0v (by simp) n8903_0_0t8
private theorem n8903_0_0j9 : SpanFeatureComponent (atomOwner ⟨8903,by decide⟩) 134 (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8903_0_0v (by simp) n8903_0_0t9
private theorem n8903_0_0j4 : SpanFeatureComponent (atomOwner ⟨8903,by decide⟩) 134 (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8903_valid endpointValue8904_valid endpointPass8903_4
private theorem n8903_0_0j10 : SpanFeatureComponent (atomOwner ⟨8903,by decide⟩) 134 (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8903_valid endpointValue8904_valid endpointPass8903_10
theorem atomReplay8903 : Numerics.SpanFeatureBounds (atomOwner ⟨8903,by decide⟩) (atomSpan ⟨8903,by decide⟩) (atomLeft ⟨8903,by decide⟩) (atomRight ⟨8903,by decide⟩) := by
  have hs : atomSpan ⟨8903,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8903,by decide⟩ = (⟨3808456579,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8903,by decide⟩ = (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8903_0_0j0
  · exact n8903_0_0j1
  · exact n8903_0_0j2
  · exact n8903_0_0j3
  · exact n8903_0_0j4
  · exact n8903_0_0j5
  · exact n8903_0_0j6
  · exact n8903_0_0j7
  · exact n8903_0_0j8
  · exact n8903_0_0j9
  · exact n8903_0_0j10
private theorem n8904_0_0j0 : SpanFeatureComponent (atomOwner ⟨8904,by decide⟩) 134 (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) (⟨3526451,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8904_0_0v (by simp) n8904_0_0t0
private theorem n8904_0_0j1 : SpanFeatureComponent (atomOwner ⟨8904,by decide⟩) 134 (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) (⟨3526451,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8904_0_0v (by simp) n8904_0_0t1
private theorem n8904_0_0j2 : SpanFeatureComponent (atomOwner ⟨8904,by decide⟩) 134 (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) (⟨3526451,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8904_0_0v (by simp) n8904_0_0t2
private theorem n8904_0_0j3 : SpanFeatureComponent (atomOwner ⟨8904,by decide⟩) 134 (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) (⟨3526451,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8904_0_0v (by simp) n8904_0_0t3
private theorem n8904_0_0j5 : SpanFeatureComponent (atomOwner ⟨8904,by decide⟩) 134 (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) (⟨3526451,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8904_0_0v (by simp) n8904_0_0t5
private theorem n8904_0_0j6 : SpanFeatureComponent (atomOwner ⟨8904,by decide⟩) 134 (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) (⟨3526451,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8904_0_0v (fun _ => activeSpan134) n8904_0_0t6
private theorem n8904_0_0j7 : SpanFeatureComponent (atomOwner ⟨8904,by decide⟩) 134 (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) (⟨3526451,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8904_0_0v (by simp) n8904_0_0t7
private theorem n8904_0_0j8 : SpanFeatureComponent (atomOwner ⟨8904,by decide⟩) 134 (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) (⟨3526451,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8904_0_0v (by simp) n8904_0_0t8
private theorem n8904_0_0j9 : SpanFeatureComponent (atomOwner ⟨8904,by decide⟩) 134 (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) (⟨3526451,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8904_0_0v (by simp) n8904_0_0t9
private theorem n8904_0_0j4 : SpanFeatureComponent (atomOwner ⟨8904,by decide⟩) 134 (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) (⟨3526451,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8904_valid endpointValue8905_valid endpointPass8904_4
private theorem n8904_0_0j10 : SpanFeatureComponent (atomOwner ⟨8904,by decide⟩) 134 (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) (⟨3526451,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8904_valid endpointValue8905_valid endpointPass8904_10
theorem atomReplay8904 : Numerics.SpanFeatureBounds (atomOwner ⟨8904,by decide⟩) (atomSpan ⟨8904,by decide⟩) (atomLeft ⟨8904,by decide⟩) (atomRight ⟨8904,by decide⟩) := by
  have hs : atomSpan ⟨8904,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8904,by decide⟩ = (⟨30468094669,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8904,by decide⟩ = (⟨3526451,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8904_0_0j0
  · exact n8904_0_0j1
  · exact n8904_0_0j2
  · exact n8904_0_0j3
  · exact n8904_0_0j4
  · exact n8904_0_0j5
  · exact n8904_0_0j6
  · exact n8904_0_0j7
  · exact n8904_0_0j8
  · exact n8904_0_0j9
  · exact n8904_0_0j10
private theorem n8905_0_0j0 : SpanFeatureComponent (atomOwner ⟨8905,by decide⟩) 134 (⟨3526451,5242880,by decide,by decide⟩ : ℚ) (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8905_0_0v (by simp) n8905_0_0t0
private theorem n8905_0_0j1 : SpanFeatureComponent (atomOwner ⟨8905,by decide⟩) 134 (⟨3526451,5242880,by decide,by decide⟩ : ℚ) (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8905_0_0v (by simp) n8905_0_0t1
private theorem n8905_0_0j2 : SpanFeatureComponent (atomOwner ⟨8905,by decide⟩) 134 (⟨3526451,5242880,by decide,by decide⟩ : ℚ) (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8905_0_0v (by simp) n8905_0_0t2
private theorem n8905_0_0j3 : SpanFeatureComponent (atomOwner ⟨8905,by decide⟩) 134 (⟨3526451,5242880,by decide,by decide⟩ : ℚ) (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8905_0_0v (by simp) n8905_0_0t3
private theorem n8905_0_0j5 : SpanFeatureComponent (atomOwner ⟨8905,by decide⟩) 134 (⟨3526451,5242880,by decide,by decide⟩ : ℚ) (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8905_0_0v (by simp) n8905_0_0t5
private theorem n8905_0_0j6 : SpanFeatureComponent (atomOwner ⟨8905,by decide⟩) 134 (⟨3526451,5242880,by decide,by decide⟩ : ℚ) (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8905_0_0v (fun _ => activeSpan134) n8905_0_0t6
private theorem n8905_0_0j7 : SpanFeatureComponent (atomOwner ⟨8905,by decide⟩) 134 (⟨3526451,5242880,by decide,by decide⟩ : ℚ) (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8905_0_0v (by simp) n8905_0_0t7
private theorem n8905_0_0j8 : SpanFeatureComponent (atomOwner ⟨8905,by decide⟩) 134 (⟨3526451,5242880,by decide,by decide⟩ : ℚ) (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8905_0_0v (by simp) n8905_0_0t8
private theorem n8905_0_0j9 : SpanFeatureComponent (atomOwner ⟨8905,by decide⟩) 134 (⟨3526451,5242880,by decide,by decide⟩ : ℚ) (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8905_0_0v (by simp) n8905_0_0t9
private theorem n8905_0_0j4 : SpanFeatureComponent (atomOwner ⟨8905,by decide⟩) 134 (⟨3526451,5242880,by decide,by decide⟩ : ℚ) (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8905_valid endpointValue8906_valid endpointPass8905_4
private theorem n8905_0_0j10 : SpanFeatureComponent (atomOwner ⟨8905,by decide⟩) 134 (⟨3526451,5242880,by decide,by decide⟩ : ℚ) (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8905_valid endpointValue8906_valid endpointPass8905_10
theorem atomReplay8905 : Numerics.SpanFeatureBounds (atomOwner ⟨8905,by decide⟩) (atomSpan ⟨8905,by decide⟩) (atomLeft ⟨8905,by decide⟩) (atomRight ⟨8905,by decide⟩) := by
  have hs : atomSpan ⟨8905,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8905,by decide⟩ = (⟨3526451,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8905,by decide⟩ = (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8905_0_0j0
  · exact n8905_0_0j1
  · exact n8905_0_0j2
  · exact n8905_0_0j3
  · exact n8905_0_0j4
  · exact n8905_0_0j5
  · exact n8905_0_0j6
  · exact n8905_0_0j7
  · exact n8905_0_0j8
  · exact n8905_0_0j9
  · exact n8905_0_0j10
private theorem n8906_0_0j0 : SpanFeatureComponent (atomOwner ⟨8906,by decide⟩) 134 (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8906_0_0v (by simp) n8906_0_0t0
private theorem n8906_0_0j1 : SpanFeatureComponent (atomOwner ⟨8906,by decide⟩) 134 (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8906_0_0v (by simp) n8906_0_0t1
private theorem n8906_0_0j2 : SpanFeatureComponent (atomOwner ⟨8906,by decide⟩) 134 (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8906_0_0v (by simp) n8906_0_0t2
private theorem n8906_0_0j3 : SpanFeatureComponent (atomOwner ⟨8906,by decide⟩) 134 (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8906_0_0v (by simp) n8906_0_0t3
private theorem n8906_0_0j5 : SpanFeatureComponent (atomOwner ⟨8906,by decide⟩) 134 (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8906_0_0v (by simp) n8906_0_0t5
private theorem n8906_0_0j6 : SpanFeatureComponent (atomOwner ⟨8906,by decide⟩) 134 (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8906_0_0v (fun _ => activeSpan134) n8906_0_0t6
private theorem n8906_0_0j7 : SpanFeatureComponent (atomOwner ⟨8906,by decide⟩) 134 (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8906_0_0v (by simp) n8906_0_0t7
private theorem n8906_0_0j8 : SpanFeatureComponent (atomOwner ⟨8906,by decide⟩) 134 (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8906_0_0v (by simp) n8906_0_0t8
private theorem n8906_0_0j9 : SpanFeatureComponent (atomOwner ⟨8906,by decide⟩) 134 (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8906_0_0v (by simp) n8906_0_0t9
private theorem n8906_0_0j4 : SpanFeatureComponent (atomOwner ⟨8906,by decide⟩) 134 (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8906_valid endpointValue8907_valid endpointPass8906_4
private theorem n8906_0_0j10 : SpanFeatureComponent (atomOwner ⟨8906,by decide⟩) 134 (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8906_valid endpointValue8907_valid endpointPass8906_10
theorem atomReplay8906 : Numerics.SpanFeatureBounds (atomOwner ⟨8906,by decide⟩) (atomSpan ⟨8906,by decide⟩) (atomLeft ⟨8906,by decide⟩) (atomRight ⟨8906,by decide⟩) := by
  have hs : atomSpan ⟨8906,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8906,by decide⟩ = (⟨30468978539,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8906,by decide⟩ = (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8906_0_0j0
  · exact n8906_0_0j1
  · exact n8906_0_0j2
  · exact n8906_0_0j3
  · exact n8906_0_0j4
  · exact n8906_0_0j5
  · exact n8906_0_0j6
  · exact n8906_0_0j7
  · exact n8906_0_0j8
  · exact n8906_0_0j9
  · exact n8906_0_0j10
private theorem n8907_0_0j0 : SpanFeatureComponent (atomOwner ⟨8907,by decide⟩) 134 (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8907_0_0v (by simp) n8907_0_0t0
private theorem n8907_0_0j1 : SpanFeatureComponent (atomOwner ⟨8907,by decide⟩) 134 (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8907_0_0v (by simp) n8907_0_0t1
private theorem n8907_0_0j2 : SpanFeatureComponent (atomOwner ⟨8907,by decide⟩) 134 (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8907_0_0v (by simp) n8907_0_0t2
private theorem n8907_0_0j3 : SpanFeatureComponent (atomOwner ⟨8907,by decide⟩) 134 (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8907_0_0v (by simp) n8907_0_0t3
private theorem n8907_0_0j5 : SpanFeatureComponent (atomOwner ⟨8907,by decide⟩) 134 (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8907_0_0v (by simp) n8907_0_0t5
private theorem n8907_0_0j6 : SpanFeatureComponent (atomOwner ⟨8907,by decide⟩) 134 (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8907_0_0v (fun _ => activeSpan134) n8907_0_0t6
private theorem n8907_0_0j7 : SpanFeatureComponent (atomOwner ⟨8907,by decide⟩) 134 (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8907_0_0v (by simp) n8907_0_0t7
private theorem n8907_0_0j8 : SpanFeatureComponent (atomOwner ⟨8907,by decide⟩) 134 (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8907_0_0v (by simp) n8907_0_0t8
private theorem n8907_0_0j9 : SpanFeatureComponent (atomOwner ⟨8907,by decide⟩) 134 (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8907_0_0v (by simp) n8907_0_0t9
private theorem n8907_0_0j4 : SpanFeatureComponent (atomOwner ⟨8907,by decide⟩) 134 (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8907_valid endpointValue8908_valid endpointPass8907_4
private theorem n8907_0_0j10 : SpanFeatureComponent (atomOwner ⟨8907,by decide⟩) 134 (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8907_valid endpointValue8908_valid endpointPass8907_10
theorem atomReplay8907 : Numerics.SpanFeatureBounds (atomOwner ⟨8907,by decide⟩) (atomSpan ⟨8907,by decide⟩) (atomLeft ⟨8907,by decide⟩) (atomRight ⟨8907,by decide⟩) := by
  have hs : atomSpan ⟨8907,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8907,by decide⟩ = (⟨761735509,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8907,by decide⟩ = (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8907_0_0j0
  · exact n8907_0_0j1
  · exact n8907_0_0j2
  · exact n8907_0_0j3
  · exact n8907_0_0j4
  · exact n8907_0_0j5
  · exact n8907_0_0j6
  · exact n8907_0_0j7
  · exact n8907_0_0j8
  · exact n8907_0_0j9
  · exact n8907_0_0j10
private theorem n8908_0_0j0 : SpanFeatureComponent (atomOwner ⟨8908,by decide⟩) 134 (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) (⟨7439039,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8908_0_0v (by simp) n8908_0_0t0
private theorem n8908_0_0j1 : SpanFeatureComponent (atomOwner ⟨8908,by decide⟩) 134 (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) (⟨7439039,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8908_0_0v (by simp) n8908_0_0t1
private theorem n8908_0_0j2 : SpanFeatureComponent (atomOwner ⟨8908,by decide⟩) 134 (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) (⟨7439039,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8908_0_0v (by simp) n8908_0_0t2
private theorem n8908_0_0j3 : SpanFeatureComponent (atomOwner ⟨8908,by decide⟩) 134 (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) (⟨7439039,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8908_0_0v (by simp) n8908_0_0t3
private theorem n8908_0_0j5 : SpanFeatureComponent (atomOwner ⟨8908,by decide⟩) 134 (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) (⟨7439039,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8908_0_0v (by simp) n8908_0_0t5
private theorem n8908_0_0j6 : SpanFeatureComponent (atomOwner ⟨8908,by decide⟩) 134 (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) (⟨7439039,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8908_0_0v (fun _ => activeSpan134) n8908_0_0t6
private theorem n8908_0_0j7 : SpanFeatureComponent (atomOwner ⟨8908,by decide⟩) 134 (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) (⟨7439039,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8908_0_0v (by simp) n8908_0_0t7
private theorem n8908_0_0j8 : SpanFeatureComponent (atomOwner ⟨8908,by decide⟩) 134 (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) (⟨7439039,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8908_0_0v (by simp) n8908_0_0t8
private theorem n8908_0_0j9 : SpanFeatureComponent (atomOwner ⟨8908,by decide⟩) 134 (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) (⟨7439039,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8908_0_0v (by simp) n8908_0_0t9
private theorem n8908_0_0j4 : SpanFeatureComponent (atomOwner ⟨8908,by decide⟩) 134 (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) (⟨7439039,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8908_valid endpointValue8909_valid endpointPass8908_4
private theorem n8908_0_0j10 : SpanFeatureComponent (atomOwner ⟨8908,by decide⟩) 134 (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) (⟨7439039,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8908_valid endpointValue8909_valid endpointPass8908_10
theorem atomReplay8908 : Numerics.SpanFeatureBounds (atomOwner ⟨8908,by decide⟩) (atomSpan ⟨8908,by decide⟩) (atomLeft ⟨8908,by decide⟩) (atomRight ⟨8908,by decide⟩) := by
  have hs : atomSpan ⟨8908,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8908,by decide⟩ = (⟨1128513411,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8908,by decide⟩ = (⟨7439039,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8908_0_0j0
  · exact n8908_0_0j1
  · exact n8908_0_0j2
  · exact n8908_0_0j3
  · exact n8908_0_0j4
  · exact n8908_0_0j5
  · exact n8908_0_0j6
  · exact n8908_0_0j7
  · exact n8908_0_0j8
  · exact n8908_0_0j9
  · exact n8908_0_0j10
private theorem n8909_0_0j0 : SpanFeatureComponent (atomOwner ⟨8909,by decide⟩) 134 (⟨7439039,11059200,by decide,by decide⟩ : ℚ) (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8909_0_0v (by simp) n8909_0_0t0
private theorem n8909_0_0j1 : SpanFeatureComponent (atomOwner ⟨8909,by decide⟩) 134 (⟨7439039,11059200,by decide,by decide⟩ : ℚ) (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8909_0_0v (by simp) n8909_0_0t1
private theorem n8909_0_0j2 : SpanFeatureComponent (atomOwner ⟨8909,by decide⟩) 134 (⟨7439039,11059200,by decide,by decide⟩ : ℚ) (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8909_0_0v (by simp) n8909_0_0t2
private theorem n8909_0_0j3 : SpanFeatureComponent (atomOwner ⟨8909,by decide⟩) 134 (⟨7439039,11059200,by decide,by decide⟩ : ℚ) (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8909_0_0v (by simp) n8909_0_0t3
private theorem n8909_0_0j5 : SpanFeatureComponent (atomOwner ⟨8909,by decide⟩) 134 (⟨7439039,11059200,by decide,by decide⟩ : ℚ) (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8909_0_0v (by simp) n8909_0_0t5
private theorem n8909_0_0j6 : SpanFeatureComponent (atomOwner ⟨8909,by decide⟩) 134 (⟨7439039,11059200,by decide,by decide⟩ : ℚ) (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8909_0_0v (fun _ => activeSpan134) n8909_0_0t6
private theorem n8909_0_0j7 : SpanFeatureComponent (atomOwner ⟨8909,by decide⟩) 134 (⟨7439039,11059200,by decide,by decide⟩ : ℚ) (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8909_0_0v (by simp) n8909_0_0t7
private theorem n8909_0_0j8 : SpanFeatureComponent (atomOwner ⟨8909,by decide⟩) 134 (⟨7439039,11059200,by decide,by decide⟩ : ℚ) (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8909_0_0v (by simp) n8909_0_0t8
private theorem n8909_0_0j9 : SpanFeatureComponent (atomOwner ⟨8909,by decide⟩) 134 (⟨7439039,11059200,by decide,by decide⟩ : ℚ) (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8909_0_0v (by simp) n8909_0_0t9
private theorem n8909_0_0j4 : SpanFeatureComponent (atomOwner ⟨8909,by decide⟩) 134 (⟨7439039,11059200,by decide,by decide⟩ : ℚ) (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8909_valid endpointValue8910_valid endpointPass8909_4
private theorem n8909_0_0j10 : SpanFeatureComponent (atomOwner ⟨8909,by decide⟩) 134 (⟨7439039,11059200,by decide,by decide⟩ : ℚ) (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8909_valid endpointValue8910_valid endpointPass8909_10
theorem atomReplay8909 : Numerics.SpanFeatureBounds (atomOwner ⟨8909,by decide⟩) (atomSpan ⟨8909,by decide⟩) (atomLeft ⟨8909,by decide⟩) (atomRight ⟨8909,by decide⟩) := by
  have hs : atomSpan ⟨8909,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8909,by decide⟩ = (⟨7439039,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8909,by decide⟩ = (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8909_0_0j0
  · exact n8909_0_0j1
  · exact n8909_0_0j2
  · exact n8909_0_0j3
  · exact n8909_0_0j4
  · exact n8909_0_0j5
  · exact n8909_0_0j6
  · exact n8909_0_0j7
  · exact n8909_0_0j8
  · exact n8909_0_0j9
  · exact n8909_0_0j10
private theorem n8910_0_0j0 : SpanFeatureComponent (atomOwner ⟨8910,by decide⟩) 134 (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) (⟨141070309,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8910_0_0v (by simp) n8910_0_0t0
private theorem n8910_0_0j1 : SpanFeatureComponent (atomOwner ⟨8910,by decide⟩) 134 (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) (⟨141070309,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8910_0_0v (by simp) n8910_0_0t1
private theorem n8910_0_0j2 : SpanFeatureComponent (atomOwner ⟨8910,by decide⟩) 134 (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) (⟨141070309,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8910_0_0v (by simp) n8910_0_0t2
private theorem n8910_0_0j3 : SpanFeatureComponent (atomOwner ⟨8910,by decide⟩) 134 (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) (⟨141070309,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8910_0_0v (by simp) n8910_0_0t3
private theorem n8910_0_0j5 : SpanFeatureComponent (atomOwner ⟨8910,by decide⟩) 134 (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) (⟨141070309,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8910_0_0v (by simp) n8910_0_0t5
private theorem n8910_0_0j6 : SpanFeatureComponent (atomOwner ⟨8910,by decide⟩) 134 (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) (⟨141070309,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8910_0_0v (fun _ => activeSpan134) n8910_0_0t6
private theorem n8910_0_0j7 : SpanFeatureComponent (atomOwner ⟨8910,by decide⟩) 134 (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) (⟨141070309,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8910_0_0v (by simp) n8910_0_0t7
private theorem n8910_0_0j8 : SpanFeatureComponent (atomOwner ⟨8910,by decide⟩) 134 (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) (⟨141070309,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8910_0_0v (by simp) n8910_0_0t8
private theorem n8910_0_0j9 : SpanFeatureComponent (atomOwner ⟨8910,by decide⟩) 134 (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) (⟨141070309,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8910_0_0v (by simp) n8910_0_0t9
private theorem n8910_0_0j4 : SpanFeatureComponent (atomOwner ⟨8910,by decide⟩) 134 (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) (⟨141070309,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8910_valid endpointValue8911_valid endpointPass8910_4
private theorem n8910_0_0j10 : SpanFeatureComponent (atomOwner ⟨8910,by decide⟩) 134 (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) (⟨141070309,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8910_valid endpointValue8911_valid endpointPass8910_10
theorem atomReplay8910 : Numerics.SpanFeatureBounds (atomOwner ⟨8910,by decide⟩) (atomSpan ⟨8910,by decide⟩) (atomLeft ⟨8910,by decide⟩) (atomRight ⟨8910,by decide⟩) := by
  have hs : atomSpan ⟨8910,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8910,by decide⟩ = (⟨6094149059,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8910,by decide⟩ = (⟨141070309,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8910_0_0j0
  · exact n8910_0_0j1
  · exact n8910_0_0j2
  · exact n8910_0_0j3
  · exact n8910_0_0j4
  · exact n8910_0_0j5
  · exact n8910_0_0j6
  · exact n8910_0_0j7
  · exact n8910_0_0j8
  · exact n8910_0_0j9
  · exact n8910_0_0j10
private theorem n8911_0_0j0 : SpanFeatureComponent (atomOwner ⟨8911,by decide⟩) 134 (⟨141070309,209715200,by decide,by decide⟩ : ℚ) (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8911_0_0v (by simp) n8911_0_0t0
private theorem n8911_0_0j1 : SpanFeatureComponent (atomOwner ⟨8911,by decide⟩) 134 (⟨141070309,209715200,by decide,by decide⟩ : ℚ) (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8911_0_0v (by simp) n8911_0_0t1
private theorem n8911_0_0j2 : SpanFeatureComponent (atomOwner ⟨8911,by decide⟩) 134 (⟨141070309,209715200,by decide,by decide⟩ : ℚ) (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8911_0_0v (by simp) n8911_0_0t2
private theorem n8911_0_0j3 : SpanFeatureComponent (atomOwner ⟨8911,by decide⟩) 134 (⟨141070309,209715200,by decide,by decide⟩ : ℚ) (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8911_0_0v (by simp) n8911_0_0t3
private theorem n8911_0_0j5 : SpanFeatureComponent (atomOwner ⟨8911,by decide⟩) 134 (⟨141070309,209715200,by decide,by decide⟩ : ℚ) (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8911_0_0v (by simp) n8911_0_0t5
private theorem n8911_0_0j6 : SpanFeatureComponent (atomOwner ⟨8911,by decide⟩) 134 (⟨141070309,209715200,by decide,by decide⟩ : ℚ) (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8911_0_0v (fun _ => activeSpan134) n8911_0_0t6
private theorem n8911_0_0j7 : SpanFeatureComponent (atomOwner ⟨8911,by decide⟩) 134 (⟨141070309,209715200,by decide,by decide⟩ : ℚ) (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8911_0_0v (by simp) n8911_0_0t7
private theorem n8911_0_0j8 : SpanFeatureComponent (atomOwner ⟨8911,by decide⟩) 134 (⟨141070309,209715200,by decide,by decide⟩ : ℚ) (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8911_0_0v (by simp) n8911_0_0t8
private theorem n8911_0_0j9 : SpanFeatureComponent (atomOwner ⟨8911,by decide⟩) 134 (⟨141070309,209715200,by decide,by decide⟩ : ℚ) (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8911_0_0v (by simp) n8911_0_0t9
private theorem n8911_0_0j4 : SpanFeatureComponent (atomOwner ⟨8911,by decide⟩) 134 (⟨141070309,209715200,by decide,by decide⟩ : ℚ) (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8911_valid endpointValue8912_valid endpointPass8911_4
private theorem n8911_0_0j10 : SpanFeatureComponent (atomOwner ⟨8911,by decide⟩) 134 (⟨141070309,209715200,by decide,by decide⟩ : ℚ) (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8911_valid endpointValue8912_valid endpointPass8911_10
theorem atomReplay8911 : Numerics.SpanFeatureBounds (atomOwner ⟨8911,by decide⟩) (atomSpan ⟨8911,by decide⟩) (atomLeft ⟨8911,by decide⟩) (atomRight ⟨8911,by decide⟩) := by
  have hs : atomSpan ⟨8911,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8911,by decide⟩ = (⟨141070309,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8911,by decide⟩ = (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8911_0_0j0
  · exact n8911_0_0j1
  · exact n8911_0_0j2
  · exact n8911_0_0j3
  · exact n8911_0_0j4
  · exact n8911_0_0j5
  · exact n8911_0_0j6
  · exact n8911_0_0j7
  · exact n8911_0_0j8
  · exact n8911_0_0j9
  · exact n8911_0_0j10
private theorem n8912_0_0j0 : SpanFeatureComponent (atomOwner ⟨8912,by decide⟩) 134 (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) (⟨476126083,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8912_0_0v (by simp) n8912_0_0t0
private theorem n8912_0_0j1 : SpanFeatureComponent (atomOwner ⟨8912,by decide⟩) 134 (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) (⟨476126083,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8912_0_0v (by simp) n8912_0_0t1
private theorem n8912_0_0j2 : SpanFeatureComponent (atomOwner ⟨8912,by decide⟩) 134 (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) (⟨476126083,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8912_0_0v (by simp) n8912_0_0t2
private theorem n8912_0_0j3 : SpanFeatureComponent (atomOwner ⟨8912,by decide⟩) 134 (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) (⟨476126083,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8912_0_0v (by simp) n8912_0_0t3
private theorem n8912_0_0j5 : SpanFeatureComponent (atomOwner ⟨8912,by decide⟩) 134 (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) (⟨476126083,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8912_0_0v (by simp) n8912_0_0t5
private theorem n8912_0_0j6 : SpanFeatureComponent (atomOwner ⟨8912,by decide⟩) 134 (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) (⟨476126083,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8912_0_0v (fun _ => activeSpan134) n8912_0_0t6
private theorem n8912_0_0j7 : SpanFeatureComponent (atomOwner ⟨8912,by decide⟩) 134 (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) (⟨476126083,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8912_0_0v (by simp) n8912_0_0t7
private theorem n8912_0_0j8 : SpanFeatureComponent (atomOwner ⟨8912,by decide⟩) 134 (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) (⟨476126083,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8912_0_0v (by simp) n8912_0_0t8
private theorem n8912_0_0j9 : SpanFeatureComponent (atomOwner ⟨8912,by decide⟩) 134 (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) (⟨476126083,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8912_0_0v (by simp) n8912_0_0t9
private theorem n8912_0_0j4 : SpanFeatureComponent (atomOwner ⟨8912,by decide⟩) 134 (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) (⟨476126083,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8912_valid endpointValue8913_valid endpointPass8912_4
private theorem n8912_0_0j10 : SpanFeatureComponent (atomOwner ⟨8912,by decide⟩) 134 (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) (⟨476126083,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8912_valid endpointValue8913_valid endpointPass8912_10
theorem atomReplay8912 : Numerics.SpanFeatureBounds (atomOwner ⟨8912,by decide⟩) (atomSpan ⟨8912,by decide⟩) (atomLeft ⟨8912,by decide⟩) (atomRight ⟨8912,by decide⟩) := by
  have hs : atomSpan ⟨8912,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8912,by decide⟩ = (⟨6094325617,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8912,by decide⟩ = (⟨476126083,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8912_0_0j0
  · exact n8912_0_0j1
  · exact n8912_0_0j2
  · exact n8912_0_0j3
  · exact n8912_0_0j4
  · exact n8912_0_0j5
  · exact n8912_0_0j6
  · exact n8912_0_0j7
  · exact n8912_0_0j8
  · exact n8912_0_0j9
  · exact n8912_0_0j10
private theorem n8913_0_0j0 : SpanFeatureComponent (atomOwner ⟨8913,by decide⟩) 134 (⟨476126083,707788800,by decide,by decide⟩ : ℚ) (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8913_0_0v (by simp) n8913_0_0t0
private theorem n8913_0_0j1 : SpanFeatureComponent (atomOwner ⟨8913,by decide⟩) 134 (⟨476126083,707788800,by decide,by decide⟩ : ℚ) (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8913_0_0v (by simp) n8913_0_0t1
private theorem n8913_0_0j2 : SpanFeatureComponent (atomOwner ⟨8913,by decide⟩) 134 (⟨476126083,707788800,by decide,by decide⟩ : ℚ) (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8913_0_0v (by simp) n8913_0_0t2
private theorem n8913_0_0j3 : SpanFeatureComponent (atomOwner ⟨8913,by decide⟩) 134 (⟨476126083,707788800,by decide,by decide⟩ : ℚ) (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8913_0_0v (by simp) n8913_0_0t3
private theorem n8913_0_0j5 : SpanFeatureComponent (atomOwner ⟨8913,by decide⟩) 134 (⟨476126083,707788800,by decide,by decide⟩ : ℚ) (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8913_0_0v (by simp) n8913_0_0t5
private theorem n8913_0_0j6 : SpanFeatureComponent (atomOwner ⟨8913,by decide⟩) 134 (⟨476126083,707788800,by decide,by decide⟩ : ℚ) (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8913_0_0v (fun _ => activeSpan134) n8913_0_0t6
private theorem n8913_0_0j7 : SpanFeatureComponent (atomOwner ⟨8913,by decide⟩) 134 (⟨476126083,707788800,by decide,by decide⟩ : ℚ) (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8913_0_0v (by simp) n8913_0_0t7
private theorem n8913_0_0j8 : SpanFeatureComponent (atomOwner ⟨8913,by decide⟩) 134 (⟨476126083,707788800,by decide,by decide⟩ : ℚ) (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8913_0_0v (by simp) n8913_0_0t8
private theorem n8913_0_0j9 : SpanFeatureComponent (atomOwner ⟨8913,by decide⟩) 134 (⟨476126083,707788800,by decide,by decide⟩ : ℚ) (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8913_0_0v (by simp) n8913_0_0t9
private theorem n8913_0_0j4 : SpanFeatureComponent (atomOwner ⟨8913,by decide⟩) 134 (⟨476126083,707788800,by decide,by decide⟩ : ℚ) (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8913_valid endpointValue8914_valid endpointPass8913_4
private theorem n8913_0_0j10 : SpanFeatureComponent (atomOwner ⟨8913,by decide⟩) 134 (⟨476126083,707788800,by decide,by decide⟩ : ℚ) (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8913_valid endpointValue8914_valid endpointPass8913_10
theorem atomReplay8913 : Numerics.SpanFeatureBounds (atomOwner ⟨8913,by decide⟩) (atomSpan ⟨8913,by decide⟩) (atomLeft ⟨8913,by decide⟩) (atomRight ⟨8913,by decide⟩) := by
  have hs : atomSpan ⟨8913,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8913,by decide⟩ = (⟨476126083,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8913,by decide⟩ = (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8913_0_0j0
  · exact n8913_0_0j1
  · exact n8913_0_0j2
  · exact n8913_0_0j3
  · exact n8913_0_0j4
  · exact n8913_0_0j5
  · exact n8913_0_0j6
  · exact n8913_0_0j7
  · exact n8913_0_0j8
  · exact n8913_0_0j9
  · exact n8913_0_0j10
private theorem n8914_0_0j0 : SpanFeatureComponent (atomOwner ⟨8914,by decide⟩) 134 (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) (⟨152364757,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8914_0_0v (by simp) n8914_0_0t0
private theorem n8914_0_0j1 : SpanFeatureComponent (atomOwner ⟨8914,by decide⟩) 134 (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) (⟨152364757,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8914_0_0v (by simp) n8914_0_0t1
private theorem n8914_0_0j2 : SpanFeatureComponent (atomOwner ⟨8914,by decide⟩) 134 (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) (⟨152364757,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8914_0_0v (by simp) n8914_0_0t2
private theorem n8914_0_0j3 : SpanFeatureComponent (atomOwner ⟨8914,by decide⟩) 134 (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) (⟨152364757,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8914_0_0v (by simp) n8914_0_0t3
private theorem n8914_0_0j5 : SpanFeatureComponent (atomOwner ⟨8914,by decide⟩) 134 (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) (⟨152364757,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8914_0_0v (by simp) n8914_0_0t5
private theorem n8914_0_0j6 : SpanFeatureComponent (atomOwner ⟨8914,by decide⟩) 134 (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) (⟨152364757,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8914_0_0v (fun _ => activeSpan134) n8914_0_0t6
private theorem n8914_0_0j7 : SpanFeatureComponent (atomOwner ⟨8914,by decide⟩) 134 (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) (⟨152364757,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8914_0_0v (by simp) n8914_0_0t7
private theorem n8914_0_0j8 : SpanFeatureComponent (atomOwner ⟨8914,by decide⟩) 134 (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) (⟨152364757,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8914_0_0v (by simp) n8914_0_0t8
private theorem n8914_0_0j9 : SpanFeatureComponent (atomOwner ⟨8914,by decide⟩) 134 (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) (⟨152364757,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8914_0_0v (by simp) n8914_0_0t9
private theorem n8914_0_0j4 : SpanFeatureComponent (atomOwner ⟨8914,by decide⟩) 134 (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) (⟨152364757,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8914_valid endpointValue8915_valid endpointPass8914_4
private theorem n8914_0_0j10 : SpanFeatureComponent (atomOwner ⟨8914,by decide⟩) 134 (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) (⟨152364757,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8914_valid endpointValue8915_valid endpointPass8914_10
theorem atomReplay8914 : Numerics.SpanFeatureBounds (atomOwner ⟨8914,by decide⟩) (atomSpan ⟨8914,by decide⟩) (atomLeft ⟨8914,by decide⟩) (atomRight ⟨8914,by decide⟩) := by
  have hs : atomSpan ⟨8914,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8914,by decide⟩ = (⟨1128611497,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8914,by decide⟩ = (⟨152364757,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8914_0_0j0
  · exact n8914_0_0j1
  · exact n8914_0_0j2
  · exact n8914_0_0j3
  · exact n8914_0_0j4
  · exact n8914_0_0j5
  · exact n8914_0_0j6
  · exact n8914_0_0j7
  · exact n8914_0_0j8
  · exact n8914_0_0j9
  · exact n8914_0_0j10
private theorem n8915_0_0j0 : SpanFeatureComponent (atomOwner ⟨8915,by decide⟩) 134 (⟨152364757,226492416,by decide,by decide⟩ : ℚ) (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8915_0_0v (by simp) n8915_0_0t0
private theorem n8915_0_0j1 : SpanFeatureComponent (atomOwner ⟨8915,by decide⟩) 134 (⟨152364757,226492416,by decide,by decide⟩ : ℚ) (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8915_0_0v (by simp) n8915_0_0t1
private theorem n8915_0_0j2 : SpanFeatureComponent (atomOwner ⟨8915,by decide⟩) 134 (⟨152364757,226492416,by decide,by decide⟩ : ℚ) (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8915_0_0v (by simp) n8915_0_0t2
private theorem n8915_0_0j3 : SpanFeatureComponent (atomOwner ⟨8915,by decide⟩) 134 (⟨152364757,226492416,by decide,by decide⟩ : ℚ) (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8915_0_0v (by simp) n8915_0_0t3
private theorem n8915_0_0j5 : SpanFeatureComponent (atomOwner ⟨8915,by decide⟩) 134 (⟨152364757,226492416,by decide,by decide⟩ : ℚ) (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8915_0_0v (by simp) n8915_0_0t5
private theorem n8915_0_0j6 : SpanFeatureComponent (atomOwner ⟨8915,by decide⟩) 134 (⟨152364757,226492416,by decide,by decide⟩ : ℚ) (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8915_0_0v (fun _ => activeSpan134) n8915_0_0t6
private theorem n8915_0_0j7 : SpanFeatureComponent (atomOwner ⟨8915,by decide⟩) 134 (⟨152364757,226492416,by decide,by decide⟩ : ℚ) (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8915_0_0v (by simp) n8915_0_0t7
private theorem n8915_0_0j8 : SpanFeatureComponent (atomOwner ⟨8915,by decide⟩) 134 (⟨152364757,226492416,by decide,by decide⟩ : ℚ) (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8915_0_0v (by simp) n8915_0_0t8
private theorem n8915_0_0j9 : SpanFeatureComponent (atomOwner ⟨8915,by decide⟩) 134 (⟨152364757,226492416,by decide,by decide⟩ : ℚ) (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8915_0_0v (by simp) n8915_0_0t9
private theorem n8915_0_0j4 : SpanFeatureComponent (atomOwner ⟨8915,by decide⟩) 134 (⟨152364757,226492416,by decide,by decide⟩ : ℚ) (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8915_valid endpointValue8916_valid endpointPass8915_4
private theorem n8915_0_0j10 : SpanFeatureComponent (atomOwner ⟨8915,by decide⟩) 134 (⟨152364757,226492416,by decide,by decide⟩ : ℚ) (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8915_valid endpointValue8916_valid endpointPass8915_10
theorem atomReplay8915 : Numerics.SpanFeatureBounds (atomOwner ⟨8915,by decide⟩) (atomSpan ⟨8915,by decide⟩) (atomLeft ⟨8915,by decide⟩) (atomRight ⟨8915,by decide⟩) := by
  have hs : atomSpan ⟨8915,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8915,by decide⟩ = (⟨152364757,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8915,by decide⟩ = (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8915_0_0j0
  · exact n8915_0_0j1
  · exact n8915_0_0j2
  · exact n8915_0_0j3
  · exact n8915_0_0j4
  · exact n8915_0_0j5
  · exact n8915_0_0j6
  · exact n8915_0_0j7
  · exact n8915_0_0j8
  · exact n8915_0_0j9
  · exact n8915_0_0j10
private theorem n8916_0_0j0 : SpanFeatureComponent (atomOwner ⟨8916,by decide⟩) 134 (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) (⟨440883,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8916_0_0v (by simp) n8916_0_0t0
private theorem n8916_0_0j1 : SpanFeatureComponent (atomOwner ⟨8916,by decide⟩) 134 (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) (⟨440883,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8916_0_0v (by simp) n8916_0_0t1
private theorem n8916_0_0j2 : SpanFeatureComponent (atomOwner ⟨8916,by decide⟩) 134 (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) (⟨440883,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8916_0_0v (by simp) n8916_0_0t2
private theorem n8916_0_0j3 : SpanFeatureComponent (atomOwner ⟨8916,by decide⟩) 134 (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) (⟨440883,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8916_0_0v (by simp) n8916_0_0t3
private theorem n8916_0_0j5 : SpanFeatureComponent (atomOwner ⟨8916,by decide⟩) 134 (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) (⟨440883,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8916_0_0v (by simp) n8916_0_0t5
private theorem n8916_0_0j6 : SpanFeatureComponent (atomOwner ⟨8916,by decide⟩) 134 (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) (⟨440883,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8916_0_0v (fun _ => activeSpan134) n8916_0_0t6
private theorem n8916_0_0j7 : SpanFeatureComponent (atomOwner ⟨8916,by decide⟩) 134 (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) (⟨440883,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8916_0_0v (by simp) n8916_0_0t7
private theorem n8916_0_0j8 : SpanFeatureComponent (atomOwner ⟨8916,by decide⟩) 134 (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) (⟨440883,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8916_0_0v (by simp) n8916_0_0t8
private theorem n8916_0_0j9 : SpanFeatureComponent (atomOwner ⟨8916,by decide⟩) 134 (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) (⟨440883,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8916_0_0v (by simp) n8916_0_0t9
private theorem n8916_0_0j4 : SpanFeatureComponent (atomOwner ⟨8916,by decide⟩) 134 (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) (⟨440883,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8916_valid endpointValue8917_valid endpointPass8916_4
private theorem n8916_0_0j10 : SpanFeatureComponent (atomOwner ⟨8916,by decide⟩) 134 (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) (⟨440883,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8916_valid endpointValue8917_valid endpointPass8916_10
theorem atomReplay8916 : Numerics.SpanFeatureBounds (atomOwner ⟨8916,by decide⟩) (atomSpan ⟨8916,by decide⟩) (atomLeft ⟨8916,by decide⟩) (atomRight ⟨8916,by decide⟩) := by
  have hs : atomSpan ⟨8916,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8916,by decide⟩ = (⟨30473392249,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8916,by decide⟩ = (⟨440883,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8916_0_0j0
  · exact n8916_0_0j1
  · exact n8916_0_0j2
  · exact n8916_0_0j3
  · exact n8916_0_0j4
  · exact n8916_0_0j5
  · exact n8916_0_0j6
  · exact n8916_0_0j7
  · exact n8916_0_0j8
  · exact n8916_0_0j9
  · exact n8916_0_0j10
private theorem n8917_0_0j0 : SpanFeatureComponent (atomOwner ⟨8917,by decide⟩) 134 (⟨440883,655360,by decide,by decide⟩ : ℚ) (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8917_0_0v (by simp) n8917_0_0t0
private theorem n8917_0_0j1 : SpanFeatureComponent (atomOwner ⟨8917,by decide⟩) 134 (⟨440883,655360,by decide,by decide⟩ : ℚ) (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8917_0_0v (by simp) n8917_0_0t1
private theorem n8917_0_0j2 : SpanFeatureComponent (atomOwner ⟨8917,by decide⟩) 134 (⟨440883,655360,by decide,by decide⟩ : ℚ) (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8917_0_0v (by simp) n8917_0_0t2
private theorem n8917_0_0j3 : SpanFeatureComponent (atomOwner ⟨8917,by decide⟩) 134 (⟨440883,655360,by decide,by decide⟩ : ℚ) (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8917_0_0v (by simp) n8917_0_0t3
private theorem n8917_0_0j5 : SpanFeatureComponent (atomOwner ⟨8917,by decide⟩) 134 (⟨440883,655360,by decide,by decide⟩ : ℚ) (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8917_0_0v (by simp) n8917_0_0t5
private theorem n8917_0_0j6 : SpanFeatureComponent (atomOwner ⟨8917,by decide⟩) 134 (⟨440883,655360,by decide,by decide⟩ : ℚ) (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8917_0_0v (fun _ => activeSpan134) n8917_0_0t6
private theorem n8917_0_0j7 : SpanFeatureComponent (atomOwner ⟨8917,by decide⟩) 134 (⟨440883,655360,by decide,by decide⟩ : ℚ) (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8917_0_0v (by simp) n8917_0_0t7
private theorem n8917_0_0j8 : SpanFeatureComponent (atomOwner ⟨8917,by decide⟩) 134 (⟨440883,655360,by decide,by decide⟩ : ℚ) (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8917_0_0v (by simp) n8917_0_0t8
private theorem n8917_0_0j9 : SpanFeatureComponent (atomOwner ⟨8917,by decide⟩) 134 (⟨440883,655360,by decide,by decide⟩ : ℚ) (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8917_0_0v (by simp) n8917_0_0t9
private theorem n8917_0_0j4 : SpanFeatureComponent (atomOwner ⟨8917,by decide⟩) 134 (⟨440883,655360,by decide,by decide⟩ : ℚ) (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8917_valid endpointValue8918_valid endpointPass8917_4
private theorem n8917_0_0j10 : SpanFeatureComponent (atomOwner ⟨8917,by decide⟩) 134 (⟨440883,655360,by decide,by decide⟩ : ℚ) (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8917_valid endpointValue8918_valid endpointPass8917_10
theorem atomReplay8917 : Numerics.SpanFeatureBounds (atomOwner ⟨8917,by decide⟩) (atomSpan ⟨8917,by decide⟩) (atomLeft ⟨8917,by decide⟩) (atomRight ⟨8917,by decide⟩) := by
  have hs : atomSpan ⟨8917,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8917,by decide⟩ = (⟨440883,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8917,by decide⟩ = (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8917_0_0j0
  · exact n8917_0_0j1
  · exact n8917_0_0j2
  · exact n8917_0_0j3
  · exact n8917_0_0j4
  · exact n8917_0_0j5
  · exact n8917_0_0j6
  · exact n8917_0_0j7
  · exact n8917_0_0j8
  · exact n8917_0_0j9
  · exact n8917_0_0j10
private theorem n8918_0_0j0 : SpanFeatureComponent (atomOwner ⟨8918,by decide⟩) 134 (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8918_0_0v (by simp) n8918_0_0t0
private theorem n8918_0_0j1 : SpanFeatureComponent (atomOwner ⟨8918,by decide⟩) 134 (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8918_0_0v (by simp) n8918_0_0t1
private theorem n8918_0_0j2 : SpanFeatureComponent (atomOwner ⟨8918,by decide⟩) 134 (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8918_0_0v (by simp) n8918_0_0t2
private theorem n8918_0_0j3 : SpanFeatureComponent (atomOwner ⟨8918,by decide⟩) 134 (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8918_0_0v (by simp) n8918_0_0t3
private theorem n8918_0_0j5 : SpanFeatureComponent (atomOwner ⟨8918,by decide⟩) 134 (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8918_0_0v (by simp) n8918_0_0t5
private theorem n8918_0_0j6 : SpanFeatureComponent (atomOwner ⟨8918,by decide⟩) 134 (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8918_0_0v (fun _ => activeSpan134) n8918_0_0t6
private theorem n8918_0_0j7 : SpanFeatureComponent (atomOwner ⟨8918,by decide⟩) 134 (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8918_0_0v (by simp) n8918_0_0t7
private theorem n8918_0_0j8 : SpanFeatureComponent (atomOwner ⟨8918,by decide⟩) 134 (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8918_0_0v (by simp) n8918_0_0t8
private theorem n8918_0_0j9 : SpanFeatureComponent (atomOwner ⟨8918,by decide⟩) 134 (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8918_0_0v (by simp) n8918_0_0t9
private theorem n8918_0_0j4 : SpanFeatureComponent (atomOwner ⟨8918,by decide⟩) 134 (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8918_valid endpointValue8919_valid endpointPass8918_4
private theorem n8918_0_0j10 : SpanFeatureComponent (atomOwner ⟨8918,by decide⟩) 134 (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8918_valid endpointValue8919_valid endpointPass8918_10
theorem atomReplay8918 : Numerics.SpanFeatureBounds (atomOwner ⟨8918,by decide⟩) (atomSpan ⟨8918,by decide⟩) (atomLeft ⟨8918,by decide⟩) (atomRight ⟨8918,by decide⟩) := by
  have hs : atomSpan ⟨8918,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8918,by decide⟩ = (⟨30474273527,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8918,by decide⟩ = (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8918_0_0j0
  · exact n8918_0_0j1
  · exact n8918_0_0j2
  · exact n8918_0_0j3
  · exact n8918_0_0j4
  · exact n8918_0_0j5
  · exact n8918_0_0j6
  · exact n8918_0_0j7
  · exact n8918_0_0j8
  · exact n8918_0_0j9
  · exact n8918_0_0j10
private theorem n8919_0_0j0 : SpanFeatureComponent (atomOwner ⟨8919,by decide⟩) 134 (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) (⟨225741883,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8919_0_0v (by simp) n8919_0_0t0
private theorem n8919_0_0j1 : SpanFeatureComponent (atomOwner ⟨8919,by decide⟩) 134 (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) (⟨225741883,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8919_0_0v (by simp) n8919_0_0t1
private theorem n8919_0_0j2 : SpanFeatureComponent (atomOwner ⟨8919,by decide⟩) 134 (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) (⟨225741883,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8919_0_0v (by simp) n8919_0_0t2
private theorem n8919_0_0j3 : SpanFeatureComponent (atomOwner ⟨8919,by decide⟩) 134 (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) (⟨225741883,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8919_0_0v (by simp) n8919_0_0t3
private theorem n8919_0_0j5 : SpanFeatureComponent (atomOwner ⟨8919,by decide⟩) 134 (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) (⟨225741883,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8919_0_0v (by simp) n8919_0_0t5
private theorem n8919_0_0j6 : SpanFeatureComponent (atomOwner ⟨8919,by decide⟩) 134 (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) (⟨225741883,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8919_0_0v (fun _ => activeSpan134) n8919_0_0t6
private theorem n8919_0_0j7 : SpanFeatureComponent (atomOwner ⟨8919,by decide⟩) 134 (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) (⟨225741883,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8919_0_0v (by simp) n8919_0_0t7
private theorem n8919_0_0j8 : SpanFeatureComponent (atomOwner ⟨8919,by decide⟩) 134 (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) (⟨225741883,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8919_0_0v (by simp) n8919_0_0t8
private theorem n8919_0_0j9 : SpanFeatureComponent (atomOwner ⟨8919,by decide⟩) 134 (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) (⟨225741883,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8919_0_0v (by simp) n8919_0_0t9
private theorem n8919_0_0j4 : SpanFeatureComponent (atomOwner ⟨8919,by decide⟩) 134 (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) (⟨225741883,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8919_valid endpointValue8920_valid endpointPass8919_4
private theorem n8919_0_0j10 : SpanFeatureComponent (atomOwner ⟨8919,by decide⟩) 134 (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) (⟨225741883,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8919_valid endpointValue8920_valid endpointPass8919_10
theorem atomReplay8919 : Numerics.SpanFeatureBounds (atomOwner ⟨8919,by decide⟩) (atomSpan ⟨8919,by decide⟩) (atomLeft ⟨8919,by decide⟩) (atomRight ⟨8919,by decide⟩) := by
  have hs : atomSpan ⟨8919,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8919,by decide⟩ = (⟨3809339243,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8919,by decide⟩ = (⟨225741883,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8919_0_0j0
  · exact n8919_0_0j1
  · exact n8919_0_0j2
  · exact n8919_0_0j3
  · exact n8919_0_0j4
  · exact n8919_0_0j5
  · exact n8919_0_0j6
  · exact n8919_0_0j7
  · exact n8919_0_0j8
  · exact n8919_0_0j9
  · exact n8919_0_0j10
private theorem n8920_0_0j0 : SpanFeatureComponent (atomOwner ⟨8920,by decide⟩) 134 (⟨225741883,335544320,by decide,by decide⟩ : ℚ) (⟨476181161,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8920_0_0v (by simp) n8920_0_0t0
private theorem n8920_0_0j1 : SpanFeatureComponent (atomOwner ⟨8920,by decide⟩) 134 (⟨225741883,335544320,by decide,by decide⟩ : ℚ) (⟨476181161,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8920_0_0v (by simp) n8920_0_0t1
private theorem n8920_0_0j2 : SpanFeatureComponent (atomOwner ⟨8920,by decide⟩) 134 (⟨225741883,335544320,by decide,by decide⟩ : ℚ) (⟨476181161,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8920_0_0v (by simp) n8920_0_0t2
private theorem n8920_0_0j3 : SpanFeatureComponent (atomOwner ⟨8920,by decide⟩) 134 (⟨225741883,335544320,by decide,by decide⟩ : ℚ) (⟨476181161,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8920_0_0v (by simp) n8920_0_0t3
private theorem n8920_0_0j5 : SpanFeatureComponent (atomOwner ⟨8920,by decide⟩) 134 (⟨225741883,335544320,by decide,by decide⟩ : ℚ) (⟨476181161,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8920_0_0v (by simp) n8920_0_0t5
private theorem n8920_0_0j6 : SpanFeatureComponent (atomOwner ⟨8920,by decide⟩) 134 (⟨225741883,335544320,by decide,by decide⟩ : ℚ) (⟨476181161,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8920_0_0v (fun _ => activeSpan134) n8920_0_0t6
private theorem n8920_0_0j7 : SpanFeatureComponent (atomOwner ⟨8920,by decide⟩) 134 (⟨225741883,335544320,by decide,by decide⟩ : ℚ) (⟨476181161,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8920_0_0v (by simp) n8920_0_0t7
private theorem n8920_0_0j8 : SpanFeatureComponent (atomOwner ⟨8920,by decide⟩) 134 (⟨225741883,335544320,by decide,by decide⟩ : ℚ) (⟨476181161,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8920_0_0v (by simp) n8920_0_0t8
private theorem n8920_0_0j9 : SpanFeatureComponent (atomOwner ⟨8920,by decide⟩) 134 (⟨225741883,335544320,by decide,by decide⟩ : ℚ) (⟨476181161,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8920_0_0v (by simp) n8920_0_0t9
private theorem n8920_0_0j4 : SpanFeatureComponent (atomOwner ⟨8920,by decide⟩) 134 (⟨225741883,335544320,by decide,by decide⟩ : ℚ) (⟨476181161,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8920_valid endpointValue8921_valid endpointPass8920_4
private theorem n8920_0_0j10 : SpanFeatureComponent (atomOwner ⟨8920,by decide⟩) 134 (⟨225741883,335544320,by decide,by decide⟩ : ℚ) (⟨476181161,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8920_valid endpointValue8921_valid endpointPass8920_10
theorem atomReplay8920 : Numerics.SpanFeatureBounds (atomOwner ⟨8920,by decide⟩) (atomSpan ⟨8920,by decide⟩) (atomLeft ⟨8920,by decide⟩) (atomRight ⟨8920,by decide⟩) := by
  have hs : atomSpan ⟨8920,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8920,by decide⟩ = (⟨225741883,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8920,by decide⟩ = (⟨476181161,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8920_0_0j0
  · exact n8920_0_0j1
  · exact n8920_0_0j2
  · exact n8920_0_0j3
  · exact n8920_0_0j4
  · exact n8920_0_0j5
  · exact n8920_0_0j6
  · exact n8920_0_0j7
  · exact n8920_0_0j8
  · exact n8920_0_0j9
  · exact n8920_0_0j10
private theorem n8921_0_0j0 : SpanFeatureComponent (atomOwner ⟨8921,by decide⟩) 134 (⟨476181161,707788800,by decide,by decide⟩ : ℚ) (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8921_0_0v (by simp) n8921_0_0t0
private theorem n8921_0_0j1 : SpanFeatureComponent (atomOwner ⟨8921,by decide⟩) 134 (⟨476181161,707788800,by decide,by decide⟩ : ℚ) (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8921_0_0v (by simp) n8921_0_0t1
private theorem n8921_0_0j2 : SpanFeatureComponent (atomOwner ⟨8921,by decide⟩) 134 (⟨476181161,707788800,by decide,by decide⟩ : ℚ) (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8921_0_0v (by simp) n8921_0_0t2
private theorem n8921_0_0j3 : SpanFeatureComponent (atomOwner ⟨8921,by decide⟩) 134 (⟨476181161,707788800,by decide,by decide⟩ : ℚ) (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8921_0_0v (by simp) n8921_0_0t3
private theorem n8921_0_0j5 : SpanFeatureComponent (atomOwner ⟨8921,by decide⟩) 134 (⟨476181161,707788800,by decide,by decide⟩ : ℚ) (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8921_0_0v (by simp) n8921_0_0t5
private theorem n8921_0_0j6 : SpanFeatureComponent (atomOwner ⟨8921,by decide⟩) 134 (⟨476181161,707788800,by decide,by decide⟩ : ℚ) (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8921_0_0v (fun _ => activeSpan134) n8921_0_0t6
private theorem n8921_0_0j7 : SpanFeatureComponent (atomOwner ⟨8921,by decide⟩) 134 (⟨476181161,707788800,by decide,by decide⟩ : ℚ) (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8921_0_0v (by simp) n8921_0_0t7
private theorem n8921_0_0j8 : SpanFeatureComponent (atomOwner ⟨8921,by decide⟩) 134 (⟨476181161,707788800,by decide,by decide⟩ : ℚ) (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8921_0_0v (by simp) n8921_0_0t8
private theorem n8921_0_0j9 : SpanFeatureComponent (atomOwner ⟨8921,by decide⟩) 134 (⟨476181161,707788800,by decide,by decide⟩ : ℚ) (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8921_0_0v (by simp) n8921_0_0t9
private theorem n8921_0_0j4 : SpanFeatureComponent (atomOwner ⟨8921,by decide⟩) 134 (⟨476181161,707788800,by decide,by decide⟩ : ℚ) (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8921_valid endpointValue8922_valid endpointPass8921_4
private theorem n8921_0_0j10 : SpanFeatureComponent (atomOwner ⟨8921,by decide⟩) 134 (⟨476181161,707788800,by decide,by decide⟩ : ℚ) (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8921_valid endpointValue8922_valid endpointPass8921_10
theorem atomReplay8921 : Numerics.SpanFeatureBounds (atomOwner ⟨8921,by decide⟩) (atomSpan ⟨8921,by decide⟩) (atomLeft ⟨8921,by decide⟩) (atomRight ⟨8921,by decide⟩) := by
  have hs : atomSpan ⟨8921,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8921,by decide⟩ = (⟨476181161,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8921,by decide⟩ = (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8921_0_0j0
  · exact n8921_0_0j1
  · exact n8921_0_0j2
  · exact n8921_0_0j3
  · exact n8921_0_0j4
  · exact n8921_0_0j5
  · exact n8921_0_0j6
  · exact n8921_0_0j7
  · exact n8921_0_0j8
  · exact n8921_0_0j9
  · exact n8921_0_0j10
private theorem n8922_0_0j0 : SpanFeatureComponent (atomOwner ⟨8922,by decide⟩) 134 (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) (⟨141094787,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8922_0_0v (by simp) n8922_0_0t0
private theorem n8922_0_0j1 : SpanFeatureComponent (atomOwner ⟨8922,by decide⟩) 134 (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) (⟨141094787,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8922_0_0v (by simp) n8922_0_0t1
private theorem n8922_0_0j2 : SpanFeatureComponent (atomOwner ⟨8922,by decide⟩) 134 (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) (⟨141094787,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8922_0_0v (by simp) n8922_0_0t2
private theorem n8922_0_0j3 : SpanFeatureComponent (atomOwner ⟨8922,by decide⟩) 134 (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) (⟨141094787,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8922_0_0v (by simp) n8922_0_0t3
private theorem n8922_0_0j5 : SpanFeatureComponent (atomOwner ⟨8922,by decide⟩) 134 (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) (⟨141094787,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8922_0_0v (by simp) n8922_0_0t5
private theorem n8922_0_0j6 : SpanFeatureComponent (atomOwner ⟨8922,by decide⟩) 134 (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) (⟨141094787,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8922_0_0v (fun _ => activeSpan134) n8922_0_0t6
private theorem n8922_0_0j7 : SpanFeatureComponent (atomOwner ⟨8922,by decide⟩) 134 (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) (⟨141094787,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8922_0_0v (by simp) n8922_0_0t7
private theorem n8922_0_0j8 : SpanFeatureComponent (atomOwner ⟨8922,by decide⟩) 134 (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) (⟨141094787,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8922_0_0v (by simp) n8922_0_0t8
private theorem n8922_0_0j9 : SpanFeatureComponent (atomOwner ⟨8922,by decide⟩) 134 (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) (⟨141094787,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8922_0_0v (by simp) n8922_0_0t9
private theorem n8922_0_0j4 : SpanFeatureComponent (atomOwner ⟨8922,by decide⟩) 134 (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) (⟨141094787,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8922_valid endpointValue8923_valid endpointPass8922_4
private theorem n8922_0_0j10 : SpanFeatureComponent (atomOwner ⟨8922,by decide⟩) 134 (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) (⟨141094787,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8922_valid endpointValue8923_valid endpointPass8922_10
theorem atomReplay8922 : Numerics.SpanFeatureBounds (atomOwner ⟨8922,by decide⟩) (atomSpan ⟨8922,by decide⟩) (atomLeft ⟨8922,by decide⟩) (atomRight ⟨8922,by decide⟩) := by
  have hs : atomSpan ⟨8922,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8922,by decide⟩ = (⟨6095206847,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8922,by decide⟩ = (⟨141094787,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8922_0_0j0
  · exact n8922_0_0j1
  · exact n8922_0_0j2
  · exact n8922_0_0j3
  · exact n8922_0_0j4
  · exact n8922_0_0j5
  · exact n8922_0_0j6
  · exact n8922_0_0j7
  · exact n8922_0_0j8
  · exact n8922_0_0j9
  · exact n8922_0_0j10
private theorem n8923_0_0j0 : SpanFeatureComponent (atomOwner ⟨8923,by decide⟩) 134 (⟨141094787,209715200,by decide,by decide⟩ : ℚ) (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8923_0_0v (by simp) n8923_0_0t0
private theorem n8923_0_0j1 : SpanFeatureComponent (atomOwner ⟨8923,by decide⟩) 134 (⟨141094787,209715200,by decide,by decide⟩ : ℚ) (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8923_0_0v (by simp) n8923_0_0t1
private theorem n8923_0_0j2 : SpanFeatureComponent (atomOwner ⟨8923,by decide⟩) 134 (⟨141094787,209715200,by decide,by decide⟩ : ℚ) (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8923_0_0v (by simp) n8923_0_0t2
private theorem n8923_0_0j3 : SpanFeatureComponent (atomOwner ⟨8923,by decide⟩) 134 (⟨141094787,209715200,by decide,by decide⟩ : ℚ) (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8923_0_0v (by simp) n8923_0_0t3
private theorem n8923_0_0j5 : SpanFeatureComponent (atomOwner ⟨8923,by decide⟩) 134 (⟨141094787,209715200,by decide,by decide⟩ : ℚ) (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8923_0_0v (by simp) n8923_0_0t5
private theorem n8923_0_0j6 : SpanFeatureComponent (atomOwner ⟨8923,by decide⟩) 134 (⟨141094787,209715200,by decide,by decide⟩ : ℚ) (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8923_0_0v (fun _ => activeSpan134) n8923_0_0t6
private theorem n8923_0_0j7 : SpanFeatureComponent (atomOwner ⟨8923,by decide⟩) 134 (⟨141094787,209715200,by decide,by decide⟩ : ℚ) (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8923_0_0v (by simp) n8923_0_0t7
private theorem n8923_0_0j8 : SpanFeatureComponent (atomOwner ⟨8923,by decide⟩) 134 (⟨141094787,209715200,by decide,by decide⟩ : ℚ) (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8923_0_0v (by simp) n8923_0_0t8
private theorem n8923_0_0j9 : SpanFeatureComponent (atomOwner ⟨8923,by decide⟩) 134 (⟨141094787,209715200,by decide,by decide⟩ : ℚ) (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8923_0_0v (by simp) n8923_0_0t9
private theorem n8923_0_0j4 : SpanFeatureComponent (atomOwner ⟨8923,by decide⟩) 134 (⟨141094787,209715200,by decide,by decide⟩ : ℚ) (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8923_valid endpointValue8924_valid endpointPass8923_4
private theorem n8923_0_0j10 : SpanFeatureComponent (atomOwner ⟨8923,by decide⟩) 134 (⟨141094787,209715200,by decide,by decide⟩ : ℚ) (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8923_valid endpointValue8924_valid endpointPass8923_10
theorem atomReplay8923 : Numerics.SpanFeatureBounds (atomOwner ⟨8923,by decide⟩) (atomSpan ⟨8923,by decide⟩) (atomLeft ⟨8923,by decide⟩) (atomRight ⟨8923,by decide⟩) := by
  have hs : atomSpan ⟨8923,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8923,by decide⟩ = (⟨141094787,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8923,by decide⟩ = (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8923_0_0j0
  · exact n8923_0_0j1
  · exact n8923_0_0j2
  · exact n8923_0_0j3
  · exact n8923_0_0j4
  · exact n8923_0_0j5
  · exact n8923_0_0j6
  · exact n8923_0_0j7
  · exact n8923_0_0j8
  · exact n8923_0_0j9
  · exact n8923_0_0j10
private theorem n8924_0_0j0 : SpanFeatureComponent (atomOwner ⟨8924,by decide⟩) 134 (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) (⟨186019,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8924_0_0v (by simp) n8924_0_0t0
private theorem n8924_0_0j1 : SpanFeatureComponent (atomOwner ⟨8924,by decide⟩) 134 (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) (⟨186019,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8924_0_0v (by simp) n8924_0_0t1
private theorem n8924_0_0j2 : SpanFeatureComponent (atomOwner ⟨8924,by decide⟩) 134 (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) (⟨186019,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8924_0_0v (by simp) n8924_0_0t2
private theorem n8924_0_0j3 : SpanFeatureComponent (atomOwner ⟨8924,by decide⟩) 134 (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) (⟨186019,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8924_0_0v (by simp) n8924_0_0t3
private theorem n8924_0_0j5 : SpanFeatureComponent (atomOwner ⟨8924,by decide⟩) 134 (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) (⟨186019,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8924_0_0v (by simp) n8924_0_0t5
private theorem n8924_0_0j6 : SpanFeatureComponent (atomOwner ⟨8924,by decide⟩) 134 (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) (⟨186019,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8924_0_0v (fun _ => activeSpan134) n8924_0_0t6
private theorem n8924_0_0j7 : SpanFeatureComponent (atomOwner ⟨8924,by decide⟩) 134 (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) (⟨186019,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8924_0_0v (by simp) n8924_0_0t7
private theorem n8924_0_0j8 : SpanFeatureComponent (atomOwner ⟨8924,by decide⟩) 134 (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) (⟨186019,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8924_0_0v (by simp) n8924_0_0t8
private theorem n8924_0_0j9 : SpanFeatureComponent (atomOwner ⟨8924,by decide⟩) 134 (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) (⟨186019,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8924_0_0v (by simp) n8924_0_0t9
private theorem n8924_0_0j4 : SpanFeatureComponent (atomOwner ⟨8924,by decide⟩) 134 (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) (⟨186019,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8924_valid endpointValue8925_valid endpointPass8924_4
private theorem n8924_0_0j10 : SpanFeatureComponent (atomOwner ⟨8924,by decide⟩) 134 (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) (⟨186019,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8924_valid endpointValue8925_valid endpointPass8924_10
theorem atomReplay8924 : Numerics.SpanFeatureBounds (atomOwner ⟨8924,by decide⟩) (atomSpan ⟨8924,by decide⟩) (atomLeft ⟨8924,by decide⟩) (atomRight ⟨8924,by decide⟩) := by
  have hs : atomSpan ⟨8924,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8924,by decide⟩ = (⟨30476913569,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8924,by decide⟩ = (⟨186019,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8924_0_0j0
  · exact n8924_0_0j1
  · exact n8924_0_0j2
  · exact n8924_0_0j3
  · exact n8924_0_0j4
  · exact n8924_0_0j5
  · exact n8924_0_0j6
  · exact n8924_0_0j7
  · exact n8924_0_0j8
  · exact n8924_0_0j9
  · exact n8924_0_0j10
private theorem n8925_0_0j0 : SpanFeatureComponent (atomOwner ⟨8925,by decide⟩) 134 (⟨186019,276480,by decide,by decide⟩ : ℚ) (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8925_0_0v (by simp) n8925_0_0t0
private theorem n8925_0_0j1 : SpanFeatureComponent (atomOwner ⟨8925,by decide⟩) 134 (⟨186019,276480,by decide,by decide⟩ : ℚ) (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8925_0_0v (by simp) n8925_0_0t1
private theorem n8925_0_0j2 : SpanFeatureComponent (atomOwner ⟨8925,by decide⟩) 134 (⟨186019,276480,by decide,by decide⟩ : ℚ) (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8925_0_0v (by simp) n8925_0_0t2
private theorem n8925_0_0j3 : SpanFeatureComponent (atomOwner ⟨8925,by decide⟩) 134 (⟨186019,276480,by decide,by decide⟩ : ℚ) (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8925_0_0v (by simp) n8925_0_0t3
private theorem n8925_0_0j5 : SpanFeatureComponent (atomOwner ⟨8925,by decide⟩) 134 (⟨186019,276480,by decide,by decide⟩ : ℚ) (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8925_0_0v (by simp) n8925_0_0t5
private theorem n8925_0_0j6 : SpanFeatureComponent (atomOwner ⟨8925,by decide⟩) 134 (⟨186019,276480,by decide,by decide⟩ : ℚ) (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8925_0_0v (fun _ => activeSpan134) n8925_0_0t6
private theorem n8925_0_0j7 : SpanFeatureComponent (atomOwner ⟨8925,by decide⟩) 134 (⟨186019,276480,by decide,by decide⟩ : ℚ) (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8925_0_0v (by simp) n8925_0_0t7
private theorem n8925_0_0j8 : SpanFeatureComponent (atomOwner ⟨8925,by decide⟩) 134 (⟨186019,276480,by decide,by decide⟩ : ℚ) (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8925_0_0v (by simp) n8925_0_0t8
private theorem n8925_0_0j9 : SpanFeatureComponent (atomOwner ⟨8925,by decide⟩) 134 (⟨186019,276480,by decide,by decide⟩ : ℚ) (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8925_0_0v (by simp) n8925_0_0t9
private theorem n8925_0_0j4 : SpanFeatureComponent (atomOwner ⟨8925,by decide⟩) 134 (⟨186019,276480,by decide,by decide⟩ : ℚ) (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8925_valid endpointValue8926_valid endpointPass8925_4
private theorem n8925_0_0j10 : SpanFeatureComponent (atomOwner ⟨8925,by decide⟩) 134 (⟨186019,276480,by decide,by decide⟩ : ℚ) (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8925_valid endpointValue8926_valid endpointPass8925_10
theorem atomReplay8925 : Numerics.SpanFeatureBounds (atomOwner ⟨8925,by decide⟩) (atomSpan ⟨8925,by decide⟩) (atomLeft ⟨8925,by decide⟩) (atomRight ⟨8925,by decide⟩) := by
  have hs : atomSpan ⟨8925,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8925,by decide⟩ = (⟨186019,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8925,by decide⟩ = (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8925_0_0j0
  · exact n8925_0_0j1
  · exact n8925_0_0j2
  · exact n8925_0_0j3
  · exact n8925_0_0j4
  · exact n8925_0_0j5
  · exact n8925_0_0j6
  · exact n8925_0_0j7
  · exact n8925_0_0j8
  · exact n8925_0_0j9
  · exact n8925_0_0j10
private theorem n8926_0_0j0 : SpanFeatureComponent (atomOwner ⟨8926,by decide⟩) 134 (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8926_0_0v (by simp) n8926_0_0t0
private theorem n8926_0_0j1 : SpanFeatureComponent (atomOwner ⟨8926,by decide⟩) 134 (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8926_0_0v (by simp) n8926_0_0t1
private theorem n8926_0_0j2 : SpanFeatureComponent (atomOwner ⟨8926,by decide⟩) 134 (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8926_0_0v (by simp) n8926_0_0t2
private theorem n8926_0_0j3 : SpanFeatureComponent (atomOwner ⟨8926,by decide⟩) 134 (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8926_0_0v (by simp) n8926_0_0t3
private theorem n8926_0_0j5 : SpanFeatureComponent (atomOwner ⟨8926,by decide⟩) 134 (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8926_0_0v (by simp) n8926_0_0t5
private theorem n8926_0_0j6 : SpanFeatureComponent (atomOwner ⟨8926,by decide⟩) 134 (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8926_0_0v (fun _ => activeSpan134) n8926_0_0t6
private theorem n8926_0_0j7 : SpanFeatureComponent (atomOwner ⟨8926,by decide⟩) 134 (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8926_0_0v (by simp) n8926_0_0t7
private theorem n8926_0_0j8 : SpanFeatureComponent (atomOwner ⟨8926,by decide⟩) 134 (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8926_0_0v (by simp) n8926_0_0t8
private theorem n8926_0_0j9 : SpanFeatureComponent (atomOwner ⟨8926,by decide⟩) 134 (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8926_0_0v (by simp) n8926_0_0t9
private theorem n8926_0_0j4 : SpanFeatureComponent (atomOwner ⟨8926,by decide⟩) 134 (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8926_valid endpointValue8927_valid endpointPass8926_4
private theorem n8926_0_0j10 : SpanFeatureComponent (atomOwner ⟨8926,by decide⟩) 134 (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8926_valid endpointValue8927_valid endpointPass8926_10
theorem atomReplay8926 : Numerics.SpanFeatureBounds (atomOwner ⟨8926,by decide⟩) (atomSpan ⟨8926,by decide⟩) (atomLeft ⟨8926,by decide⟩) (atomRight ⟨8926,by decide⟩) := by
  have hs : atomSpan ⟨8926,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8926,by decide⟩ = (⟨1128807117,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8926,by decide⟩ = (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8926_0_0j0
  · exact n8926_0_0j1
  · exact n8926_0_0j2
  · exact n8926_0_0j3
  · exact n8926_0_0j4
  · exact n8926_0_0j5
  · exact n8926_0_0j6
  · exact n8926_0_0j7
  · exact n8926_0_0j8
  · exact n8926_0_0j9
  · exact n8926_0_0j10
private theorem n8927_0_0j0 : SpanFeatureComponent (atomOwner ⟨8927,by decide⟩) 134 (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8927_0_0v (by simp) n8927_0_0t0
private theorem n8927_0_0j1 : SpanFeatureComponent (atomOwner ⟨8927,by decide⟩) 134 (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8927_0_0v (by simp) n8927_0_0t1
private theorem n8927_0_0j2 : SpanFeatureComponent (atomOwner ⟨8927,by decide⟩) 134 (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8927_0_0v (by simp) n8927_0_0t2
private theorem n8927_0_0j3 : SpanFeatureComponent (atomOwner ⟨8927,by decide⟩) 134 (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8927_0_0v (by simp) n8927_0_0t3
private theorem n8927_0_0j5 : SpanFeatureComponent (atomOwner ⟨8927,by decide⟩) 134 (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8927_0_0v (by simp) n8927_0_0t5
private theorem n8927_0_0j6 : SpanFeatureComponent (atomOwner ⟨8927,by decide⟩) 134 (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8927_0_0v (fun _ => activeSpan134) n8927_0_0t6
private theorem n8927_0_0j7 : SpanFeatureComponent (atomOwner ⟨8927,by decide⟩) 134 (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8927_0_0v (by simp) n8927_0_0t7
private theorem n8927_0_0j8 : SpanFeatureComponent (atomOwner ⟨8927,by decide⟩) 134 (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8927_0_0v (by simp) n8927_0_0t8
private theorem n8927_0_0j9 : SpanFeatureComponent (atomOwner ⟨8927,by decide⟩) 134 (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8927_0_0v (by simp) n8927_0_0t9
private theorem n8927_0_0j4 : SpanFeatureComponent (atomOwner ⟨8927,by decide⟩) 134 (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8927_valid endpointValue8928_valid endpointPass8927_4
private theorem n8927_0_0j10 : SpanFeatureComponent (atomOwner ⟨8927,by decide⟩) 134 (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8927_valid endpointValue8928_valid endpointPass8927_10
theorem atomReplay8927 : Numerics.SpanFeatureBounds (atomOwner ⟨8927,by decide⟩) (atomSpan ⟨8927,by decide⟩) (atomLeft ⟨8927,by decide⟩) (atomRight ⟨8927,by decide⟩) := by
  have hs : atomSpan ⟨8927,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8927,by decide⟩ = (⟨761955779,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8927,by decide⟩ = (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8927_0_0j0
  · exact n8927_0_0j1
  · exact n8927_0_0j2
  · exact n8927_0_0j3
  · exact n8927_0_0j4
  · exact n8927_0_0j5
  · exact n8927_0_0j6
  · exact n8927_0_0j7
  · exact n8927_0_0j8
  · exact n8927_0_0j9
  · exact n8927_0_0j10

theorem replayPart278 : CoversIndices AtomReplayed 8896 8928 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8896 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8896
  · intro h
    exact atomReplay8897
  · intro h
    exact atomReplay8898
  · intro h
    exact atomReplay8899
  · intro h
    exact atomReplay8900
  · intro h
    exact atomReplay8901
  · intro h
    exact atomReplay8902
  · intro h
    exact atomReplay8903
  · intro h
    exact atomReplay8904
  · intro h
    exact atomReplay8905
  · intro h
    exact atomReplay8906
  · intro h
    exact atomReplay8907
  · intro h
    exact atomReplay8908
  · intro h
    exact atomReplay8909
  · intro h
    exact atomReplay8910
  · intro h
    exact atomReplay8911
  · intro h
    exact atomReplay8912
  · intro h
    exact atomReplay8913
  · intro h
    exact atomReplay8914
  · intro h
    exact atomReplay8915
  · intro h
    exact atomReplay8916
  · intro h
    exact atomReplay8917
  · intro h
    exact atomReplay8918
  · intro h
    exact atomReplay8919
  · intro h
    exact atomReplay8920
  · intro h
    exact atomReplay8921
  · intro h
    exact atomReplay8922
  · intro h
    exact atomReplay8923
  · intro h
    exact atomReplay8924
  · intro h
    exact atomReplay8925
  · intro h
    exact atomReplay8926
  · intro h
    exact atomReplay8927
end Frankl.CertificateFeature
