import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part269
import Frankl.CertificateFeatureReplay.Part267
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8608_0_0j0 : SpanFeatureComponent (atomOwner ⟨8608,by decide⟩) 134 (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) (⟨474382871,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8608_0_0v (by simp) n8608_0_0t0
private theorem n8608_0_0j1 : SpanFeatureComponent (atomOwner ⟨8608,by decide⟩) 134 (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) (⟨474382871,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8608_0_0v (by simp) n8608_0_0t1
private theorem n8608_0_0j2 : SpanFeatureComponent (atomOwner ⟨8608,by decide⟩) 134 (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) (⟨474382871,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8608_0_0v (by simp) n8608_0_0t2
private theorem n8608_0_0j3 : SpanFeatureComponent (atomOwner ⟨8608,by decide⟩) 134 (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) (⟨474382871,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8608_0_0v (by simp) n8608_0_0t3
private theorem n8608_0_0j5 : SpanFeatureComponent (atomOwner ⟨8608,by decide⟩) 134 (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) (⟨474382871,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8608_0_0v (by simp) n8608_0_0t5
private theorem n8608_0_0j6 : SpanFeatureComponent (atomOwner ⟨8608,by decide⟩) 134 (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) (⟨474382871,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8608_0_0v (fun _ => activeSpan134) n8608_0_0t6
private theorem n8608_0_0j7 : SpanFeatureComponent (atomOwner ⟨8608,by decide⟩) 134 (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) (⟨474382871,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8608_0_0v (by simp) n8608_0_0t7
private theorem n8608_0_0j8 : SpanFeatureComponent (atomOwner ⟨8608,by decide⟩) 134 (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) (⟨474382871,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8608_0_0v (by simp) n8608_0_0t8
private theorem n8608_0_0j9 : SpanFeatureComponent (atomOwner ⟨8608,by decide⟩) 134 (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) (⟨474382871,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8608_0_0v (by simp) n8608_0_0t9
private theorem n8608_0_0j4 : SpanFeatureComponent (atomOwner ⟨8608,by decide⟩) 134 (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) (⟨474382871,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8608_valid endpointValue8609_valid endpointPass8608_4
private theorem n8608_0_0j10 : SpanFeatureComponent (atomOwner ⟨8608,by decide⟩) 134 (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) (⟨474382871,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8608_valid endpointValue8609_valid endpointPass8608_10
theorem atomReplay8608 : Numerics.SpanFeatureBounds (atomOwner ⟨8608,by decide⟩) (atomSpan ⟨8608,by decide⟩) (atomLeft ⟨8608,by decide⟩) (atomRight ⟨8608,by decide⟩) := by
  have hs : atomSpan ⟨8608,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8608,by decide⟩ = (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8608,by decide⟩ = (⟨474382871,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8608_0_0j0
  · exact n8608_0_0j1
  · exact n8608_0_0j2
  · exact n8608_0_0j3
  · exact n8608_0_0j4
  · exact n8608_0_0j5
  · exact n8608_0_0j6
  · exact n8608_0_0j7
  · exact n8608_0_0j8
  · exact n8608_0_0j9
  · exact n8608_0_0j10
private theorem n8609_0_0j0 : SpanFeatureComponent (atomOwner ⟨8609,by decide⟩) 134 (⟨474382871,707788800,by decide,by decide⟩ : ℚ) (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8609_0_0v (by simp) n8609_0_0t0
private theorem n8609_0_0j1 : SpanFeatureComponent (atomOwner ⟨8609,by decide⟩) 134 (⟨474382871,707788800,by decide,by decide⟩ : ℚ) (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8609_0_0v (by simp) n8609_0_0t1
private theorem n8609_0_0j2 : SpanFeatureComponent (atomOwner ⟨8609,by decide⟩) 134 (⟨474382871,707788800,by decide,by decide⟩ : ℚ) (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8609_0_0v (by simp) n8609_0_0t2
private theorem n8609_0_0j3 : SpanFeatureComponent (atomOwner ⟨8609,by decide⟩) 134 (⟨474382871,707788800,by decide,by decide⟩ : ℚ) (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8609_0_0v (by simp) n8609_0_0t3
private theorem n8609_0_0j5 : SpanFeatureComponent (atomOwner ⟨8609,by decide⟩) 134 (⟨474382871,707788800,by decide,by decide⟩ : ℚ) (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8609_0_0v (by simp) n8609_0_0t5
private theorem n8609_0_0j6 : SpanFeatureComponent (atomOwner ⟨8609,by decide⟩) 134 (⟨474382871,707788800,by decide,by decide⟩ : ℚ) (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8609_0_0v (fun _ => activeSpan134) n8609_0_0t6
private theorem n8609_0_0j7 : SpanFeatureComponent (atomOwner ⟨8609,by decide⟩) 134 (⟨474382871,707788800,by decide,by decide⟩ : ℚ) (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8609_0_0v (by simp) n8609_0_0t7
private theorem n8609_0_0j8 : SpanFeatureComponent (atomOwner ⟨8609,by decide⟩) 134 (⟨474382871,707788800,by decide,by decide⟩ : ℚ) (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8609_0_0v (by simp) n8609_0_0t8
private theorem n8609_0_0j9 : SpanFeatureComponent (atomOwner ⟨8609,by decide⟩) 134 (⟨474382871,707788800,by decide,by decide⟩ : ℚ) (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8609_0_0v (by simp) n8609_0_0t9
private theorem n8609_0_0j4 : SpanFeatureComponent (atomOwner ⟨8609,by decide⟩) 134 (⟨474382871,707788800,by decide,by decide⟩ : ℚ) (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8609_valid endpointValue8610_valid endpointPass8609_4
private theorem n8609_0_0j10 : SpanFeatureComponent (atomOwner ⟨8609,by decide⟩) 134 (⟨474382871,707788800,by decide,by decide⟩ : ℚ) (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8609_valid endpointValue8610_valid endpointPass8609_10
theorem atomReplay8609 : Numerics.SpanFeatureBounds (atomOwner ⟨8609,by decide⟩) (atomSpan ⟨8609,by decide⟩) (atomLeft ⟨8609,by decide⟩) (atomRight ⟨8609,by decide⟩) := by
  have hs : atomSpan ⟨8609,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8609,by decide⟩ = (⟨474382871,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8609,by decide⟩ = (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8609_0_0j0
  · exact n8609_0_0j1
  · exact n8609_0_0j2
  · exact n8609_0_0j3
  · exact n8609_0_0j4
  · exact n8609_0_0j5
  · exact n8609_0_0j6
  · exact n8609_0_0j7
  · exact n8609_0_0j8
  · exact n8609_0_0j9
  · exact n8609_0_0j10
private theorem n8610_0_0j0 : SpanFeatureComponent (atomOwner ⟨8610,by decide⟩) 134 (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) (⟨140559759,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8610_0_0v (by simp) n8610_0_0t0
private theorem n8610_0_0j1 : SpanFeatureComponent (atomOwner ⟨8610,by decide⟩) 134 (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) (⟨140559759,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8610_0_0v (by simp) n8610_0_0t1
private theorem n8610_0_0j2 : SpanFeatureComponent (atomOwner ⟨8610,by decide⟩) 134 (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) (⟨140559759,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8610_0_0v (by simp) n8610_0_0t2
private theorem n8610_0_0j3 : SpanFeatureComponent (atomOwner ⟨8610,by decide⟩) 134 (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) (⟨140559759,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8610_0_0v (by simp) n8610_0_0t3
private theorem n8610_0_0j5 : SpanFeatureComponent (atomOwner ⟨8610,by decide⟩) 134 (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) (⟨140559759,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8610_0_0v (by simp) n8610_0_0t5
private theorem n8610_0_0j6 : SpanFeatureComponent (atomOwner ⟨8610,by decide⟩) 134 (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) (⟨140559759,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8610_0_0v (fun _ => activeSpan134) n8610_0_0t6
private theorem n8610_0_0j7 : SpanFeatureComponent (atomOwner ⟨8610,by decide⟩) 134 (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) (⟨140559759,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8610_0_0v (by simp) n8610_0_0t7
private theorem n8610_0_0j8 : SpanFeatureComponent (atomOwner ⟨8610,by decide⟩) 134 (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) (⟨140559759,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8610_0_0v (by simp) n8610_0_0t8
private theorem n8610_0_0j9 : SpanFeatureComponent (atomOwner ⟨8610,by decide⟩) 134 (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) (⟨140559759,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8610_0_0v (by simp) n8610_0_0t9
private theorem n8610_0_0j4 : SpanFeatureComponent (atomOwner ⟨8610,by decide⟩) 134 (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) (⟨140559759,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8610_valid endpointValue8611_valid endpointPass8610_4
private theorem n8610_0_0j10 : SpanFeatureComponent (atomOwner ⟨8610,by decide⟩) 134 (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) (⟨140559759,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8610_valid endpointValue8611_valid endpointPass8610_10
theorem atomReplay8610 : Numerics.SpanFeatureBounds (atomOwner ⟨8610,by decide⟩) (atomSpan ⟨8610,by decide⟩) (atomLeft ⟨8610,by decide⟩) (atomRight ⟨8610,by decide⟩) := by
  have hs : atomSpan ⟨8610,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8610,by decide⟩ = (⟨6072140999,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8610,by decide⟩ = (⟨140559759,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8610_0_0j0
  · exact n8610_0_0j1
  · exact n8610_0_0j2
  · exact n8610_0_0j3
  · exact n8610_0_0j4
  · exact n8610_0_0j5
  · exact n8610_0_0j6
  · exact n8610_0_0j7
  · exact n8610_0_0j8
  · exact n8610_0_0j9
  · exact n8610_0_0j10
private theorem n8611_0_0j0 : SpanFeatureComponent (atomOwner ⟨8611,by decide⟩) 134 (⟨140559759,209715200,by decide,by decide⟩ : ℚ) (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8611_0_0v (by simp) n8611_0_0t0
private theorem n8611_0_0j1 : SpanFeatureComponent (atomOwner ⟨8611,by decide⟩) 134 (⟨140559759,209715200,by decide,by decide⟩ : ℚ) (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8611_0_0v (by simp) n8611_0_0t1
private theorem n8611_0_0j2 : SpanFeatureComponent (atomOwner ⟨8611,by decide⟩) 134 (⟨140559759,209715200,by decide,by decide⟩ : ℚ) (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8611_0_0v (by simp) n8611_0_0t2
private theorem n8611_0_0j3 : SpanFeatureComponent (atomOwner ⟨8611,by decide⟩) 134 (⟨140559759,209715200,by decide,by decide⟩ : ℚ) (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8611_0_0v (by simp) n8611_0_0t3
private theorem n8611_0_0j5 : SpanFeatureComponent (atomOwner ⟨8611,by decide⟩) 134 (⟨140559759,209715200,by decide,by decide⟩ : ℚ) (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8611_0_0v (by simp) n8611_0_0t5
private theorem n8611_0_0j6 : SpanFeatureComponent (atomOwner ⟨8611,by decide⟩) 134 (⟨140559759,209715200,by decide,by decide⟩ : ℚ) (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8611_0_0v (fun _ => activeSpan134) n8611_0_0t6
private theorem n8611_0_0j7 : SpanFeatureComponent (atomOwner ⟨8611,by decide⟩) 134 (⟨140559759,209715200,by decide,by decide⟩ : ℚ) (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8611_0_0v (by simp) n8611_0_0t7
private theorem n8611_0_0j8 : SpanFeatureComponent (atomOwner ⟨8611,by decide⟩) 134 (⟨140559759,209715200,by decide,by decide⟩ : ℚ) (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8611_0_0v (by simp) n8611_0_0t8
private theorem n8611_0_0j9 : SpanFeatureComponent (atomOwner ⟨8611,by decide⟩) 134 (⟨140559759,209715200,by decide,by decide⟩ : ℚ) (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8611_0_0v (by simp) n8611_0_0t9
private theorem n8611_0_0j4 : SpanFeatureComponent (atomOwner ⟨8611,by decide⟩) 134 (⟨140559759,209715200,by decide,by decide⟩ : ℚ) (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8611_valid endpointValue8612_valid endpointPass8611_4
private theorem n8611_0_0j10 : SpanFeatureComponent (atomOwner ⟨8611,by decide⟩) 134 (⟨140559759,209715200,by decide,by decide⟩ : ℚ) (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8611_valid endpointValue8612_valid endpointPass8611_10
theorem atomReplay8611 : Numerics.SpanFeatureBounds (atomOwner ⟨8611,by decide⟩) (atomSpan ⟨8611,by decide⟩) (atomLeft ⟨8611,by decide⟩) (atomRight ⟨8611,by decide⟩) := by
  have hs : atomSpan ⟨8611,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8611,by decide⟩ = (⟨140559759,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8611,by decide⟩ = (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8611_0_0j0
  · exact n8611_0_0j1
  · exact n8611_0_0j2
  · exact n8611_0_0j3
  · exact n8611_0_0j4
  · exact n8611_0_0j5
  · exact n8611_0_0j6
  · exact n8611_0_0j7
  · exact n8611_0_0j8
  · exact n8611_0_0j9
  · exact n8611_0_0j10
private theorem n8612_0_0j0 : SpanFeatureComponent (atomOwner ⟨8612,by decide⟩) 134 (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) (⟨59299451,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8612_0_0v (by simp) n8612_0_0t0
private theorem n8612_0_0j1 : SpanFeatureComponent (atomOwner ⟨8612,by decide⟩) 134 (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) (⟨59299451,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8612_0_0v (by simp) n8612_0_0t1
private theorem n8612_0_0j2 : SpanFeatureComponent (atomOwner ⟨8612,by decide⟩) 134 (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) (⟨59299451,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8612_0_0v (by simp) n8612_0_0t2
private theorem n8612_0_0j3 : SpanFeatureComponent (atomOwner ⟨8612,by decide⟩) 134 (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) (⟨59299451,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8612_0_0v (by simp) n8612_0_0t3
private theorem n8612_0_0j5 : SpanFeatureComponent (atomOwner ⟨8612,by decide⟩) 134 (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) (⟨59299451,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8612_0_0v (by simp) n8612_0_0t5
private theorem n8612_0_0j6 : SpanFeatureComponent (atomOwner ⟨8612,by decide⟩) 134 (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) (⟨59299451,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8612_0_0v (fun _ => activeSpan134) n8612_0_0t6
private theorem n8612_0_0j7 : SpanFeatureComponent (atomOwner ⟨8612,by decide⟩) 134 (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) (⟨59299451,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8612_0_0v (by simp) n8612_0_0t7
private theorem n8612_0_0j8 : SpanFeatureComponent (atomOwner ⟨8612,by decide⟩) 134 (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) (⟨59299451,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8612_0_0v (by simp) n8612_0_0t8
private theorem n8612_0_0j9 : SpanFeatureComponent (atomOwner ⟨8612,by decide⟩) 134 (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) (⟨59299451,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8612_0_0v (by simp) n8612_0_0t9
private theorem n8612_0_0j4 : SpanFeatureComponent (atomOwner ⟨8612,by decide⟩) 134 (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) (⟨59299451,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8612_valid endpointValue8613_valid endpointPass8612_4
private theorem n8612_0_0j10 : SpanFeatureComponent (atomOwner ⟨8612,by decide⟩) 134 (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) (⟨59299451,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8612_valid endpointValue8613_valid endpointPass8612_10
theorem atomReplay8612 : Numerics.SpanFeatureBounds (atomOwner ⟨8612,by decide⟩) (atomSpan ⟨8612,by decide⟩) (atomLeft ⟨8612,by decide⟩) (atomRight ⟨8612,by decide⟩) := by
  have hs : atomSpan ⟨8612,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8612,by decide⟩ = (⟨6072222517,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8612,by decide⟩ = (⟨59299451,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8612_0_0j0
  · exact n8612_0_0j1
  · exact n8612_0_0j2
  · exact n8612_0_0j3
  · exact n8612_0_0j4
  · exact n8612_0_0j5
  · exact n8612_0_0j6
  · exact n8612_0_0j7
  · exact n8612_0_0j8
  · exact n8612_0_0j9
  · exact n8612_0_0j10
private theorem n8613_0_0j0 : SpanFeatureComponent (atomOwner ⟨8613,by decide⟩) 134 (⟨59299451,88473600,by decide,by decide⟩ : ℚ) (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8613_0_0v (by simp) n8613_0_0t0
private theorem n8613_0_0j1 : SpanFeatureComponent (atomOwner ⟨8613,by decide⟩) 134 (⟨59299451,88473600,by decide,by decide⟩ : ℚ) (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8613_0_0v (by simp) n8613_0_0t1
private theorem n8613_0_0j2 : SpanFeatureComponent (atomOwner ⟨8613,by decide⟩) 134 (⟨59299451,88473600,by decide,by decide⟩ : ℚ) (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8613_0_0v (by simp) n8613_0_0t2
private theorem n8613_0_0j3 : SpanFeatureComponent (atomOwner ⟨8613,by decide⟩) 134 (⟨59299451,88473600,by decide,by decide⟩ : ℚ) (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8613_0_0v (by simp) n8613_0_0t3
private theorem n8613_0_0j5 : SpanFeatureComponent (atomOwner ⟨8613,by decide⟩) 134 (⟨59299451,88473600,by decide,by decide⟩ : ℚ) (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8613_0_0v (by simp) n8613_0_0t5
private theorem n8613_0_0j6 : SpanFeatureComponent (atomOwner ⟨8613,by decide⟩) 134 (⟨59299451,88473600,by decide,by decide⟩ : ℚ) (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8613_0_0v (fun _ => activeSpan134) n8613_0_0t6
private theorem n8613_0_0j7 : SpanFeatureComponent (atomOwner ⟨8613,by decide⟩) 134 (⟨59299451,88473600,by decide,by decide⟩ : ℚ) (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8613_0_0v (by simp) n8613_0_0t7
private theorem n8613_0_0j8 : SpanFeatureComponent (atomOwner ⟨8613,by decide⟩) 134 (⟨59299451,88473600,by decide,by decide⟩ : ℚ) (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8613_0_0v (by simp) n8613_0_0t8
private theorem n8613_0_0j9 : SpanFeatureComponent (atomOwner ⟨8613,by decide⟩) 134 (⟨59299451,88473600,by decide,by decide⟩ : ℚ) (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8613_0_0v (by simp) n8613_0_0t9
private theorem n8613_0_0j4 : SpanFeatureComponent (atomOwner ⟨8613,by decide⟩) 134 (⟨59299451,88473600,by decide,by decide⟩ : ℚ) (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8613_valid endpointValue8614_valid endpointPass8613_4
private theorem n8613_0_0j10 : SpanFeatureComponent (atomOwner ⟨8613,by decide⟩) 134 (⟨59299451,88473600,by decide,by decide⟩ : ℚ) (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8613_valid endpointValue8614_valid endpointPass8613_10
theorem atomReplay8613 : Numerics.SpanFeatureBounds (atomOwner ⟨8613,by decide⟩) (atomSpan ⟨8613,by decide⟩) (atomLeft ⟨8613,by decide⟩) (atomRight ⟨8613,by decide⟩) := by
  have hs : atomSpan ⟨8613,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8613,by decide⟩ = (⟨59299451,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8613,by decide⟩ = (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8613_0_0j0
  · exact n8613_0_0j1
  · exact n8613_0_0j2
  · exact n8613_0_0j3
  · exact n8613_0_0j4
  · exact n8613_0_0j5
  · exact n8613_0_0j6
  · exact n8613_0_0j7
  · exact n8613_0_0j8
  · exact n8613_0_0j9
  · exact n8613_0_0j10
private theorem n8614_0_0j0 : SpanFeatureComponent (atomOwner ⟨8614,by decide⟩) 134 (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) (⟨151808683,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8614_0_0v (by simp) n8614_0_0t0
private theorem n8614_0_0j1 : SpanFeatureComponent (atomOwner ⟨8614,by decide⟩) 134 (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) (⟨151808683,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8614_0_0v (by simp) n8614_0_0t1
private theorem n8614_0_0j2 : SpanFeatureComponent (atomOwner ⟨8614,by decide⟩) 134 (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) (⟨151808683,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8614_0_0v (by simp) n8614_0_0t2
private theorem n8614_0_0j3 : SpanFeatureComponent (atomOwner ⟨8614,by decide⟩) 134 (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) (⟨151808683,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8614_0_0v (by simp) n8614_0_0t3
private theorem n8614_0_0j5 : SpanFeatureComponent (atomOwner ⟨8614,by decide⟩) 134 (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) (⟨151808683,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8614_0_0v (by simp) n8614_0_0t5
private theorem n8614_0_0j6 : SpanFeatureComponent (atomOwner ⟨8614,by decide⟩) 134 (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) (⟨151808683,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8614_0_0v (fun _ => activeSpan134) n8614_0_0t6
private theorem n8614_0_0j7 : SpanFeatureComponent (atomOwner ⟨8614,by decide⟩) 134 (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) (⟨151808683,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8614_0_0v (by simp) n8614_0_0t7
private theorem n8614_0_0j8 : SpanFeatureComponent (atomOwner ⟨8614,by decide⟩) 134 (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) (⟨151808683,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8614_0_0v (by simp) n8614_0_0t8
private theorem n8614_0_0j9 : SpanFeatureComponent (atomOwner ⟨8614,by decide⟩) 134 (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) (⟨151808683,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8614_0_0v (by simp) n8614_0_0t9
private theorem n8614_0_0j4 : SpanFeatureComponent (atomOwner ⟨8614,by decide⟩) 134 (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) (⟨151808683,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8614_valid endpointValue8615_valid endpointPass8614_4
private theorem n8614_0_0j10 : SpanFeatureComponent (atomOwner ⟨8614,by decide⟩) 134 (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) (⟨151808683,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8614_valid endpointValue8615_valid endpointPass8614_10
theorem atomReplay8614 : Numerics.SpanFeatureBounds (atomOwner ⟨8614,by decide⟩) (atomSpan ⟨8614,by decide⟩) (atomLeft ⟨8614,by decide⟩) (atomRight ⟨8614,by decide⟩) := by
  have hs : atomSpan ⟨8614,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8614,by decide⟩ = (⟨1124500997,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8614,by decide⟩ = (⟨151808683,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8614_0_0j0
  · exact n8614_0_0j1
  · exact n8614_0_0j2
  · exact n8614_0_0j3
  · exact n8614_0_0j4
  · exact n8614_0_0j5
  · exact n8614_0_0j6
  · exact n8614_0_0j7
  · exact n8614_0_0j8
  · exact n8614_0_0j9
  · exact n8614_0_0j10
private theorem n8615_0_0j0 : SpanFeatureComponent (atomOwner ⟨8615,by decide⟩) 134 (⟨151808683,226492416,by decide,by decide⟩ : ℚ) (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8615_0_0v (by simp) n8615_0_0t0
private theorem n8615_0_0j1 : SpanFeatureComponent (atomOwner ⟨8615,by decide⟩) 134 (⟨151808683,226492416,by decide,by decide⟩ : ℚ) (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8615_0_0v (by simp) n8615_0_0t1
private theorem n8615_0_0j2 : SpanFeatureComponent (atomOwner ⟨8615,by decide⟩) 134 (⟨151808683,226492416,by decide,by decide⟩ : ℚ) (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8615_0_0v (by simp) n8615_0_0t2
private theorem n8615_0_0j3 : SpanFeatureComponent (atomOwner ⟨8615,by decide⟩) 134 (⟨151808683,226492416,by decide,by decide⟩ : ℚ) (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8615_0_0v (by simp) n8615_0_0t3
private theorem n8615_0_0j5 : SpanFeatureComponent (atomOwner ⟨8615,by decide⟩) 134 (⟨151808683,226492416,by decide,by decide⟩ : ℚ) (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8615_0_0v (by simp) n8615_0_0t5
private theorem n8615_0_0j6 : SpanFeatureComponent (atomOwner ⟨8615,by decide⟩) 134 (⟨151808683,226492416,by decide,by decide⟩ : ℚ) (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8615_0_0v (fun _ => activeSpan134) n8615_0_0t6
private theorem n8615_0_0j7 : SpanFeatureComponent (atomOwner ⟨8615,by decide⟩) 134 (⟨151808683,226492416,by decide,by decide⟩ : ℚ) (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8615_0_0v (by simp) n8615_0_0t7
private theorem n8615_0_0j8 : SpanFeatureComponent (atomOwner ⟨8615,by decide⟩) 134 (⟨151808683,226492416,by decide,by decide⟩ : ℚ) (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8615_0_0v (by simp) n8615_0_0t8
private theorem n8615_0_0j9 : SpanFeatureComponent (atomOwner ⟨8615,by decide⟩) 134 (⟨151808683,226492416,by decide,by decide⟩ : ℚ) (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8615_0_0v (by simp) n8615_0_0t9
private theorem n8615_0_0j4 : SpanFeatureComponent (atomOwner ⟨8615,by decide⟩) 134 (⟨151808683,226492416,by decide,by decide⟩ : ℚ) (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8615_valid endpointValue8616_valid endpointPass8615_4
private theorem n8615_0_0j10 : SpanFeatureComponent (atomOwner ⟨8615,by decide⟩) 134 (⟨151808683,226492416,by decide,by decide⟩ : ℚ) (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8615_valid endpointValue8616_valid endpointPass8615_10
theorem atomReplay8615 : Numerics.SpanFeatureBounds (atomOwner ⟨8615,by decide⟩) (atomSpan ⟨8615,by decide⟩) (atomLeft ⟨8615,by decide⟩) (atomRight ⟨8615,by decide⟩) := by
  have hs : atomSpan ⟨8615,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8615,by decide⟩ = (⟨151808683,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8615,by decide⟩ = (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8615_0_0j0
  · exact n8615_0_0j1
  · exact n8615_0_0j2
  · exact n8615_0_0j3
  · exact n8615_0_0j4
  · exact n8615_0_0j5
  · exact n8615_0_0j6
  · exact n8615_0_0j7
  · exact n8615_0_0j8
  · exact n8615_0_0j9
  · exact n8615_0_0j10
private theorem n8616_0_0j0 : SpanFeatureComponent (atomOwner ⟨8616,by decide⟩) 134 (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) (⟨3514139,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8616_0_0v (by simp) n8616_0_0t0
private theorem n8616_0_0j1 : SpanFeatureComponent (atomOwner ⟨8616,by decide⟩) 134 (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) (⟨3514139,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8616_0_0v (by simp) n8616_0_0t1
private theorem n8616_0_0j2 : SpanFeatureComponent (atomOwner ⟨8616,by decide⟩) 134 (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) (⟨3514139,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8616_0_0v (by simp) n8616_0_0t2
private theorem n8616_0_0j3 : SpanFeatureComponent (atomOwner ⟨8616,by decide⟩) 134 (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) (⟨3514139,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8616_0_0v (by simp) n8616_0_0t3
private theorem n8616_0_0j5 : SpanFeatureComponent (atomOwner ⟨8616,by decide⟩) 134 (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) (⟨3514139,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8616_0_0v (by simp) n8616_0_0t5
private theorem n8616_0_0j6 : SpanFeatureComponent (atomOwner ⟨8616,by decide⟩) 134 (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) (⟨3514139,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8616_0_0v (fun _ => activeSpan134) n8616_0_0t6
private theorem n8616_0_0j7 : SpanFeatureComponent (atomOwner ⟨8616,by decide⟩) 134 (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) (⟨3514139,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8616_0_0v (by simp) n8616_0_0t7
private theorem n8616_0_0j8 : SpanFeatureComponent (atomOwner ⟨8616,by decide⟩) 134 (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) (⟨3514139,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8616_0_0v (by simp) n8616_0_0t8
private theorem n8616_0_0j9 : SpanFeatureComponent (atomOwner ⟨8616,by decide⟩) 134 (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) (⟨3514139,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8616_0_0v (by simp) n8616_0_0t9
private theorem n8616_0_0j4 : SpanFeatureComponent (atomOwner ⟨8616,by decide⟩) 134 (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) (⟨3514139,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8616_valid endpointValue8617_valid endpointPass8616_4
private theorem n8616_0_0j10 : SpanFeatureComponent (atomOwner ⟨8616,by decide⟩) 134 (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) (⟨3514139,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8616_valid endpointValue8617_valid endpointPass8616_10
theorem atomReplay8616 : Numerics.SpanFeatureBounds (atomOwner ⟨8616,by decide⟩) (atomSpan ⟨8616,by decide⟩) (atomLeft ⟨8616,by decide⟩) (atomRight ⟨8616,by decide⟩) := by
  have hs : atomSpan ⟨8616,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8616,by decide⟩ = (⟨30361947949,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8616,by decide⟩ = (⟨3514139,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8616_0_0j0
  · exact n8616_0_0j1
  · exact n8616_0_0j2
  · exact n8616_0_0j3
  · exact n8616_0_0j4
  · exact n8616_0_0j5
  · exact n8616_0_0j6
  · exact n8616_0_0j7
  · exact n8616_0_0j8
  · exact n8616_0_0j9
  · exact n8616_0_0j10
private theorem n8617_0_0j0 : SpanFeatureComponent (atomOwner ⟨8617,by decide⟩) 134 (⟨3514139,5242880,by decide,by decide⟩ : ℚ) (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8617_0_0v (by simp) n8617_0_0t0
private theorem n8617_0_0j1 : SpanFeatureComponent (atomOwner ⟨8617,by decide⟩) 134 (⟨3514139,5242880,by decide,by decide⟩ : ℚ) (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8617_0_0v (by simp) n8617_0_0t1
private theorem n8617_0_0j2 : SpanFeatureComponent (atomOwner ⟨8617,by decide⟩) 134 (⟨3514139,5242880,by decide,by decide⟩ : ℚ) (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8617_0_0v (by simp) n8617_0_0t2
private theorem n8617_0_0j3 : SpanFeatureComponent (atomOwner ⟨8617,by decide⟩) 134 (⟨3514139,5242880,by decide,by decide⟩ : ℚ) (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8617_0_0v (by simp) n8617_0_0t3
private theorem n8617_0_0j5 : SpanFeatureComponent (atomOwner ⟨8617,by decide⟩) 134 (⟨3514139,5242880,by decide,by decide⟩ : ℚ) (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8617_0_0v (by simp) n8617_0_0t5
private theorem n8617_0_0j6 : SpanFeatureComponent (atomOwner ⟨8617,by decide⟩) 134 (⟨3514139,5242880,by decide,by decide⟩ : ℚ) (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8617_0_0v (fun _ => activeSpan134) n8617_0_0t6
private theorem n8617_0_0j7 : SpanFeatureComponent (atomOwner ⟨8617,by decide⟩) 134 (⟨3514139,5242880,by decide,by decide⟩ : ℚ) (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8617_0_0v (by simp) n8617_0_0t7
private theorem n8617_0_0j8 : SpanFeatureComponent (atomOwner ⟨8617,by decide⟩) 134 (⟨3514139,5242880,by decide,by decide⟩ : ℚ) (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8617_0_0v (by simp) n8617_0_0t8
private theorem n8617_0_0j9 : SpanFeatureComponent (atomOwner ⟨8617,by decide⟩) 134 (⟨3514139,5242880,by decide,by decide⟩ : ℚ) (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8617_0_0v (by simp) n8617_0_0t9
private theorem n8617_0_0j4 : SpanFeatureComponent (atomOwner ⟨8617,by decide⟩) 134 (⟨3514139,5242880,by decide,by decide⟩ : ℚ) (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8617_valid endpointValue8618_valid endpointPass8617_4
private theorem n8617_0_0j10 : SpanFeatureComponent (atomOwner ⟨8617,by decide⟩) 134 (⟨3514139,5242880,by decide,by decide⟩ : ℚ) (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8617_valid endpointValue8618_valid endpointPass8617_10
theorem atomReplay8617 : Numerics.SpanFeatureBounds (atomOwner ⟨8617,by decide⟩) (atomSpan ⟨8617,by decide⟩) (atomLeft ⟨8617,by decide⟩) (atomRight ⟨8617,by decide⟩) := by
  have hs : atomSpan ⟨8617,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8617,by decide⟩ = (⟨3514139,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8617,by decide⟩ = (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8617_0_0j0
  · exact n8617_0_0j1
  · exact n8617_0_0j2
  · exact n8617_0_0j3
  · exact n8617_0_0j4
  · exact n8617_0_0j5
  · exact n8617_0_0j6
  · exact n8617_0_0j7
  · exact n8617_0_0j8
  · exact n8617_0_0j9
  · exact n8617_0_0j10
private theorem n8618_0_0j0 : SpanFeatureComponent (atomOwner ⟨8618,by decide⟩) 134 (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8618_0_0v (by simp) n8618_0_0t0
private theorem n8618_0_0j1 : SpanFeatureComponent (atomOwner ⟨8618,by decide⟩) 134 (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8618_0_0v (by simp) n8618_0_0t1
private theorem n8618_0_0j2 : SpanFeatureComponent (atomOwner ⟨8618,by decide⟩) 134 (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8618_0_0v (by simp) n8618_0_0t2
private theorem n8618_0_0j3 : SpanFeatureComponent (atomOwner ⟨8618,by decide⟩) 134 (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8618_0_0v (by simp) n8618_0_0t3
private theorem n8618_0_0j5 : SpanFeatureComponent (atomOwner ⟨8618,by decide⟩) 134 (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8618_0_0v (by simp) n8618_0_0t5
private theorem n8618_0_0j6 : SpanFeatureComponent (atomOwner ⟨8618,by decide⟩) 134 (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8618_0_0v (fun _ => activeSpan134) n8618_0_0t6
private theorem n8618_0_0j7 : SpanFeatureComponent (atomOwner ⟨8618,by decide⟩) 134 (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8618_0_0v (by simp) n8618_0_0t7
private theorem n8618_0_0j8 : SpanFeatureComponent (atomOwner ⟨8618,by decide⟩) 134 (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8618_0_0v (by simp) n8618_0_0t8
private theorem n8618_0_0j9 : SpanFeatureComponent (atomOwner ⟨8618,by decide⟩) 134 (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8618_0_0v (by simp) n8618_0_0t9
private theorem n8618_0_0j4 : SpanFeatureComponent (atomOwner ⟨8618,by decide⟩) 134 (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8618_valid endpointValue8619_valid endpointPass8618_4
private theorem n8618_0_0j10 : SpanFeatureComponent (atomOwner ⟨8618,by decide⟩) 134 (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8618_valid endpointValue8619_valid endpointPass8618_10
theorem atomReplay8618 : Numerics.SpanFeatureBounds (atomOwner ⟨8618,by decide⟩) (atomSpan ⟨8618,by decide⟩) (atomLeft ⟨8618,by decide⟩) (atomRight ⟨8618,by decide⟩) := by
  have hs : atomSpan ⟨8618,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8618,by decide⟩ = (⟨30362375627,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8618,by decide⟩ = (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8618_0_0j0
  · exact n8618_0_0j1
  · exact n8618_0_0j2
  · exact n8618_0_0j3
  · exact n8618_0_0j4
  · exact n8618_0_0j5
  · exact n8618_0_0j6
  · exact n8618_0_0j7
  · exact n8618_0_0j8
  · exact n8618_0_0j9
  · exact n8618_0_0j10
private theorem n8619_0_0j0 : SpanFeatureComponent (atomOwner ⟨8619,by decide⟩) 134 (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) (⟨224909703,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8619_0_0v (by simp) n8619_0_0t0
private theorem n8619_0_0j1 : SpanFeatureComponent (atomOwner ⟨8619,by decide⟩) 134 (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) (⟨224909703,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8619_0_0v (by simp) n8619_0_0t1
private theorem n8619_0_0j2 : SpanFeatureComponent (atomOwner ⟨8619,by decide⟩) 134 (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) (⟨224909703,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8619_0_0v (by simp) n8619_0_0t2
private theorem n8619_0_0j3 : SpanFeatureComponent (atomOwner ⟨8619,by decide⟩) 134 (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) (⟨224909703,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8619_0_0v (by simp) n8619_0_0t3
private theorem n8619_0_0j5 : SpanFeatureComponent (atomOwner ⟨8619,by decide⟩) 134 (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) (⟨224909703,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8619_0_0v (by simp) n8619_0_0t5
private theorem n8619_0_0j6 : SpanFeatureComponent (atomOwner ⟨8619,by decide⟩) 134 (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) (⟨224909703,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8619_0_0v (fun _ => activeSpan134) n8619_0_0t6
private theorem n8619_0_0j7 : SpanFeatureComponent (atomOwner ⟨8619,by decide⟩) 134 (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) (⟨224909703,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8619_0_0v (by simp) n8619_0_0t7
private theorem n8619_0_0j8 : SpanFeatureComponent (atomOwner ⟨8619,by decide⟩) 134 (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) (⟨224909703,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8619_0_0v (by simp) n8619_0_0t8
private theorem n8619_0_0j9 : SpanFeatureComponent (atomOwner ⟨8619,by decide⟩) 134 (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) (⟨224909703,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8619_0_0v (by simp) n8619_0_0t9
private theorem n8619_0_0j4 : SpanFeatureComponent (atomOwner ⟨8619,by decide⟩) 134 (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) (⟨224909703,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8619_valid endpointValue8620_valid endpointPass8619_4
private theorem n8619_0_0j10 : SpanFeatureComponent (atomOwner ⟨8619,by decide⟩) 134 (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) (⟨224909703,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8619_valid endpointValue8620_valid endpointPass8619_10
theorem atomReplay8619 : Numerics.SpanFeatureBounds (atomOwner ⟨8619,by decide⟩) (atomSpan ⟨8619,by decide⟩) (atomLeft ⟨8619,by decide⟩) (atomRight ⟨8619,by decide⟩) := by
  have hs : atomSpan ⟨8619,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8619,by decide⟩ = (⟨3795323993,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8619,by decide⟩ = (⟨224909703,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8619_0_0j0
  · exact n8619_0_0j1
  · exact n8619_0_0j2
  · exact n8619_0_0j3
  · exact n8619_0_0j4
  · exact n8619_0_0j5
  · exact n8619_0_0j6
  · exact n8619_0_0j7
  · exact n8619_0_0j8
  · exact n8619_0_0j9
  · exact n8619_0_0j10
private theorem n8620_0_0j0 : SpanFeatureComponent (atomOwner ⟨8620,by decide⟩) 134 (⟨224909703,335544320,by decide,by decide⟩ : ℚ) (⟨7412849,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8620_0_0v (by simp) n8620_0_0t0
private theorem n8620_0_0j1 : SpanFeatureComponent (atomOwner ⟨8620,by decide⟩) 134 (⟨224909703,335544320,by decide,by decide⟩ : ℚ) (⟨7412849,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8620_0_0v (by simp) n8620_0_0t1
private theorem n8620_0_0j2 : SpanFeatureComponent (atomOwner ⟨8620,by decide⟩) 134 (⟨224909703,335544320,by decide,by decide⟩ : ℚ) (⟨7412849,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8620_0_0v (by simp) n8620_0_0t2
private theorem n8620_0_0j3 : SpanFeatureComponent (atomOwner ⟨8620,by decide⟩) 134 (⟨224909703,335544320,by decide,by decide⟩ : ℚ) (⟨7412849,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8620_0_0v (by simp) n8620_0_0t3
private theorem n8620_0_0j5 : SpanFeatureComponent (atomOwner ⟨8620,by decide⟩) 134 (⟨224909703,335544320,by decide,by decide⟩ : ℚ) (⟨7412849,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8620_0_0v (by simp) n8620_0_0t5
private theorem n8620_0_0j6 : SpanFeatureComponent (atomOwner ⟨8620,by decide⟩) 134 (⟨224909703,335544320,by decide,by decide⟩ : ℚ) (⟨7412849,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8620_0_0v (fun _ => activeSpan134) n8620_0_0t6
private theorem n8620_0_0j7 : SpanFeatureComponent (atomOwner ⟨8620,by decide⟩) 134 (⟨224909703,335544320,by decide,by decide⟩ : ℚ) (⟨7412849,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8620_0_0v (by simp) n8620_0_0t7
private theorem n8620_0_0j8 : SpanFeatureComponent (atomOwner ⟨8620,by decide⟩) 134 (⟨224909703,335544320,by decide,by decide⟩ : ℚ) (⟨7412849,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8620_0_0v (by simp) n8620_0_0t8
private theorem n8620_0_0j9 : SpanFeatureComponent (atomOwner ⟨8620,by decide⟩) 134 (⟨224909703,335544320,by decide,by decide⟩ : ℚ) (⟨7412849,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8620_0_0v (by simp) n8620_0_0t9
private theorem n8620_0_0j4 : SpanFeatureComponent (atomOwner ⟨8620,by decide⟩) 134 (⟨224909703,335544320,by decide,by decide⟩ : ℚ) (⟨7412849,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8620_valid endpointValue8621_valid endpointPass8620_4
private theorem n8620_0_0j10 : SpanFeatureComponent (atomOwner ⟨8620,by decide⟩) 134 (⟨224909703,335544320,by decide,by decide⟩ : ℚ) (⟨7412849,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8620_valid endpointValue8621_valid endpointPass8620_10
theorem atomReplay8620 : Numerics.SpanFeatureBounds (atomOwner ⟨8620,by decide⟩) (atomSpan ⟨8620,by decide⟩) (atomLeft ⟨8620,by decide⟩) (atomRight ⟨8620,by decide⟩) := by
  have hs : atomSpan ⟨8620,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8620,by decide⟩ = (⟨224909703,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8620,by decide⟩ = (⟨7412849,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8620_0_0j0
  · exact n8620_0_0j1
  · exact n8620_0_0j2
  · exact n8620_0_0j3
  · exact n8620_0_0j4
  · exact n8620_0_0j5
  · exact n8620_0_0j6
  · exact n8620_0_0j7
  · exact n8620_0_0j8
  · exact n8620_0_0j9
  · exact n8620_0_0j10
private theorem n8621_0_0j0 : SpanFeatureComponent (atomOwner ⟨8621,by decide⟩) 134 (⟨7412849,11059200,by decide,by decide⟩ : ℚ) (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8621_0_0v (by simp) n8621_0_0t0
private theorem n8621_0_0j1 : SpanFeatureComponent (atomOwner ⟨8621,by decide⟩) 134 (⟨7412849,11059200,by decide,by decide⟩ : ℚ) (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8621_0_0v (by simp) n8621_0_0t1
private theorem n8621_0_0j2 : SpanFeatureComponent (atomOwner ⟨8621,by decide⟩) 134 (⟨7412849,11059200,by decide,by decide⟩ : ℚ) (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8621_0_0v (by simp) n8621_0_0t2
private theorem n8621_0_0j3 : SpanFeatureComponent (atomOwner ⟨8621,by decide⟩) 134 (⟨7412849,11059200,by decide,by decide⟩ : ℚ) (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8621_0_0v (by simp) n8621_0_0t3
private theorem n8621_0_0j5 : SpanFeatureComponent (atomOwner ⟨8621,by decide⟩) 134 (⟨7412849,11059200,by decide,by decide⟩ : ℚ) (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8621_0_0v (by simp) n8621_0_0t5
private theorem n8621_0_0j6 : SpanFeatureComponent (atomOwner ⟨8621,by decide⟩) 134 (⟨7412849,11059200,by decide,by decide⟩ : ℚ) (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8621_0_0v (fun _ => activeSpan134) n8621_0_0t6
private theorem n8621_0_0j7 : SpanFeatureComponent (atomOwner ⟨8621,by decide⟩) 134 (⟨7412849,11059200,by decide,by decide⟩ : ℚ) (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8621_0_0v (by simp) n8621_0_0t7
private theorem n8621_0_0j8 : SpanFeatureComponent (atomOwner ⟨8621,by decide⟩) 134 (⟨7412849,11059200,by decide,by decide⟩ : ℚ) (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8621_0_0v (by simp) n8621_0_0t8
private theorem n8621_0_0j9 : SpanFeatureComponent (atomOwner ⟨8621,by decide⟩) 134 (⟨7412849,11059200,by decide,by decide⟩ : ℚ) (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8621_0_0v (by simp) n8621_0_0t9
private theorem n8621_0_0j4 : SpanFeatureComponent (atomOwner ⟨8621,by decide⟩) 134 (⟨7412849,11059200,by decide,by decide⟩ : ℚ) (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8621_valid endpointValue8622_valid endpointPass8621_4
private theorem n8621_0_0j10 : SpanFeatureComponent (atomOwner ⟨8621,by decide⟩) 134 (⟨7412849,11059200,by decide,by decide⟩ : ℚ) (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8621_valid endpointValue8622_valid endpointPass8621_10
theorem atomReplay8621 : Numerics.SpanFeatureBounds (atomOwner ⟨8621,by decide⟩) (atomSpan ⟨8621,by decide⟩) (atomLeft ⟨8621,by decide⟩) (atomRight ⟨8621,by decide⟩) := by
  have hs : atomSpan ⟨8621,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8621,by decide⟩ = (⟨7412849,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8621,by decide⟩ = (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8621_0_0j0
  · exact n8621_0_0j1
  · exact n8621_0_0j2
  · exact n8621_0_0j3
  · exact n8621_0_0j4
  · exact n8621_0_0j5
  · exact n8621_0_0j6
  · exact n8621_0_0j7
  · exact n8621_0_0j8
  · exact n8621_0_0j9
  · exact n8621_0_0j10
private theorem n8622_0_0j0 : SpanFeatureComponent (atomOwner ⟨8622,by decide⟩) 134 (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) (⟨140571637,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8622_0_0v (by simp) n8622_0_0t0
private theorem n8622_0_0j1 : SpanFeatureComponent (atomOwner ⟨8622,by decide⟩) 134 (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) (⟨140571637,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8622_0_0v (by simp) n8622_0_0t1
private theorem n8622_0_0j2 : SpanFeatureComponent (atomOwner ⟨8622,by decide⟩) 134 (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) (⟨140571637,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8622_0_0v (by simp) n8622_0_0t2
private theorem n8622_0_0j3 : SpanFeatureComponent (atomOwner ⟨8622,by decide⟩) 134 (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) (⟨140571637,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8622_0_0v (by simp) n8622_0_0t3
private theorem n8622_0_0j5 : SpanFeatureComponent (atomOwner ⟨8622,by decide⟩) 134 (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) (⟨140571637,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8622_0_0v (by simp) n8622_0_0t5
private theorem n8622_0_0j6 : SpanFeatureComponent (atomOwner ⟨8622,by decide⟩) 134 (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) (⟨140571637,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8622_0_0v (fun _ => activeSpan134) n8622_0_0t6
private theorem n8622_0_0j7 : SpanFeatureComponent (atomOwner ⟨8622,by decide⟩) 134 (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) (⟨140571637,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8622_0_0v (by simp) n8622_0_0t7
private theorem n8622_0_0j8 : SpanFeatureComponent (atomOwner ⟨8622,by decide⟩) 134 (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) (⟨140571637,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8622_0_0v (by simp) n8622_0_0t8
private theorem n8622_0_0j9 : SpanFeatureComponent (atomOwner ⟨8622,by decide⟩) 134 (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) (⟨140571637,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8622_0_0v (by simp) n8622_0_0t9
private theorem n8622_0_0j4 : SpanFeatureComponent (atomOwner ⟨8622,by decide⟩) 134 (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) (⟨140571637,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8622_valid endpointValue8623_valid endpointPass8622_4
private theorem n8622_0_0j10 : SpanFeatureComponent (atomOwner ⟨8622,by decide⟩) 134 (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) (⟨140571637,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8622_valid endpointValue8623_valid endpointPass8622_10
theorem atomReplay8622 : Numerics.SpanFeatureBounds (atomOwner ⟨8622,by decide⟩) (atomSpan ⟨8622,by decide⟩) (atomLeft ⟨8622,by decide⟩) (atomRight ⟨8622,by decide⟩) := by
  have hs : atomSpan ⟨8622,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8622,by decide⟩ = (⟨6072650147,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8622,by decide⟩ = (⟨140571637,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8622_0_0j0
  · exact n8622_0_0j1
  · exact n8622_0_0j2
  · exact n8622_0_0j3
  · exact n8622_0_0j4
  · exact n8622_0_0j5
  · exact n8622_0_0j6
  · exact n8622_0_0j7
  · exact n8622_0_0j8
  · exact n8622_0_0j9
  · exact n8622_0_0j10
private theorem n8623_0_0j0 : SpanFeatureComponent (atomOwner ⟨8623,by decide⟩) 134 (⟨140571637,209715200,by decide,by decide⟩ : ℚ) (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8623_0_0v (by simp) n8623_0_0t0
private theorem n8623_0_0j1 : SpanFeatureComponent (atomOwner ⟨8623,by decide⟩) 134 (⟨140571637,209715200,by decide,by decide⟩ : ℚ) (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8623_0_0v (by simp) n8623_0_0t1
private theorem n8623_0_0j2 : SpanFeatureComponent (atomOwner ⟨8623,by decide⟩) 134 (⟨140571637,209715200,by decide,by decide⟩ : ℚ) (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8623_0_0v (by simp) n8623_0_0t2
private theorem n8623_0_0j3 : SpanFeatureComponent (atomOwner ⟨8623,by decide⟩) 134 (⟨140571637,209715200,by decide,by decide⟩ : ℚ) (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8623_0_0v (by simp) n8623_0_0t3
private theorem n8623_0_0j5 : SpanFeatureComponent (atomOwner ⟨8623,by decide⟩) 134 (⟨140571637,209715200,by decide,by decide⟩ : ℚ) (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8623_0_0v (by simp) n8623_0_0t5
private theorem n8623_0_0j6 : SpanFeatureComponent (atomOwner ⟨8623,by decide⟩) 134 (⟨140571637,209715200,by decide,by decide⟩ : ℚ) (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8623_0_0v (fun _ => activeSpan134) n8623_0_0t6
private theorem n8623_0_0j7 : SpanFeatureComponent (atomOwner ⟨8623,by decide⟩) 134 (⟨140571637,209715200,by decide,by decide⟩ : ℚ) (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8623_0_0v (by simp) n8623_0_0t7
private theorem n8623_0_0j8 : SpanFeatureComponent (atomOwner ⟨8623,by decide⟩) 134 (⟨140571637,209715200,by decide,by decide⟩ : ℚ) (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8623_0_0v (by simp) n8623_0_0t8
private theorem n8623_0_0j9 : SpanFeatureComponent (atomOwner ⟨8623,by decide⟩) 134 (⟨140571637,209715200,by decide,by decide⟩ : ℚ) (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8623_0_0v (by simp) n8623_0_0t9
private theorem n8623_0_0j4 : SpanFeatureComponent (atomOwner ⟨8623,by decide⟩) 134 (⟨140571637,209715200,by decide,by decide⟩ : ℚ) (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8623_valid endpointValue8624_valid endpointPass8623_4
private theorem n8623_0_0j10 : SpanFeatureComponent (atomOwner ⟨8623,by decide⟩) 134 (⟨140571637,209715200,by decide,by decide⟩ : ℚ) (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8623_valid endpointValue8624_valid endpointPass8623_10
theorem atomReplay8623 : Numerics.SpanFeatureBounds (atomOwner ⟨8623,by decide⟩) (atomSpan ⟨8623,by decide⟩) (atomLeft ⟨8623,by decide⟩) (atomRight ⟨8623,by decide⟩) := by
  have hs : atomSpan ⟨8623,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8623,by decide⟩ = (⟨140571637,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8623,by decide⟩ = (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8623_0_0j0
  · exact n8623_0_0j1
  · exact n8623_0_0j2
  · exact n8623_0_0j3
  · exact n8623_0_0j4
  · exact n8623_0_0j5
  · exact n8623_0_0j6
  · exact n8623_0_0j7
  · exact n8623_0_0j8
  · exact n8623_0_0j9
  · exact n8623_0_0j10
private theorem n8624_0_0j0 : SpanFeatureComponent (atomOwner ⟨8624,by decide⟩) 134 (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) (⟨94887263,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8624_0_0v (by simp) n8624_0_0t0
private theorem n8624_0_0j1 : SpanFeatureComponent (atomOwner ⟨8624,by decide⟩) 134 (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) (⟨94887263,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8624_0_0v (by simp) n8624_0_0t1
private theorem n8624_0_0j2 : SpanFeatureComponent (atomOwner ⟨8624,by decide⟩) 134 (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) (⟨94887263,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8624_0_0v (by simp) n8624_0_0t2
private theorem n8624_0_0j3 : SpanFeatureComponent (atomOwner ⟨8624,by decide⟩) 134 (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) (⟨94887263,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8624_0_0v (by simp) n8624_0_0t3
private theorem n8624_0_0j5 : SpanFeatureComponent (atomOwner ⟨8624,by decide⟩) 134 (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) (⟨94887263,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8624_0_0v (by simp) n8624_0_0t5
private theorem n8624_0_0j6 : SpanFeatureComponent (atomOwner ⟨8624,by decide⟩) 134 (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) (⟨94887263,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8624_0_0v (fun _ => activeSpan134) n8624_0_0t6
private theorem n8624_0_0j7 : SpanFeatureComponent (atomOwner ⟨8624,by decide⟩) 134 (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) (⟨94887263,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8624_0_0v (by simp) n8624_0_0t7
private theorem n8624_0_0j8 : SpanFeatureComponent (atomOwner ⟨8624,by decide⟩) 134 (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) (⟨94887263,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8624_0_0v (by simp) n8624_0_0t8
private theorem n8624_0_0j9 : SpanFeatureComponent (atomOwner ⟨8624,by decide⟩) 134 (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) (⟨94887263,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8624_0_0v (by simp) n8624_0_0t9
private theorem n8624_0_0j4 : SpanFeatureComponent (atomOwner ⟨8624,by decide⟩) 134 (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) (⟨94887263,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8624_valid endpointValue8625_valid endpointPass8624_4
private theorem n8624_0_0j10 : SpanFeatureComponent (atomOwner ⟨8624,by decide⟩) 134 (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) (⟨94887263,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8624_valid endpointValue8625_valid endpointPass8624_10
theorem atomReplay8624 : Numerics.SpanFeatureBounds (atomOwner ⟨8624,by decide⟩) (atomSpan ⟨8624,by decide⟩) (atomLeft ⟨8624,by decide⟩) (atomRight ⟨8624,by decide⟩) := by
  have hs : atomSpan ⟨8624,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8624,by decide⟩ = (⟨30363698069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8624,by decide⟩ = (⟨94887263,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8624_0_0j0
  · exact n8624_0_0j1
  · exact n8624_0_0j2
  · exact n8624_0_0j3
  · exact n8624_0_0j4
  · exact n8624_0_0j5
  · exact n8624_0_0j6
  · exact n8624_0_0j7
  · exact n8624_0_0j8
  · exact n8624_0_0j9
  · exact n8624_0_0j10
private theorem n8625_0_0j0 : SpanFeatureComponent (atomOwner ⟨8625,by decide⟩) 134 (⟨94887263,141557760,by decide,by decide⟩ : ℚ) (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8625_0_0v (by simp) n8625_0_0t0
private theorem n8625_0_0j1 : SpanFeatureComponent (atomOwner ⟨8625,by decide⟩) 134 (⟨94887263,141557760,by decide,by decide⟩ : ℚ) (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8625_0_0v (by simp) n8625_0_0t1
private theorem n8625_0_0j2 : SpanFeatureComponent (atomOwner ⟨8625,by decide⟩) 134 (⟨94887263,141557760,by decide,by decide⟩ : ℚ) (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8625_0_0v (by simp) n8625_0_0t2
private theorem n8625_0_0j3 : SpanFeatureComponent (atomOwner ⟨8625,by decide⟩) 134 (⟨94887263,141557760,by decide,by decide⟩ : ℚ) (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8625_0_0v (by simp) n8625_0_0t3
private theorem n8625_0_0j5 : SpanFeatureComponent (atomOwner ⟨8625,by decide⟩) 134 (⟨94887263,141557760,by decide,by decide⟩ : ℚ) (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8625_0_0v (by simp) n8625_0_0t5
private theorem n8625_0_0j6 : SpanFeatureComponent (atomOwner ⟨8625,by decide⟩) 134 (⟨94887263,141557760,by decide,by decide⟩ : ℚ) (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8625_0_0v (fun _ => activeSpan134) n8625_0_0t6
private theorem n8625_0_0j7 : SpanFeatureComponent (atomOwner ⟨8625,by decide⟩) 134 (⟨94887263,141557760,by decide,by decide⟩ : ℚ) (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8625_0_0v (by simp) n8625_0_0t7
private theorem n8625_0_0j8 : SpanFeatureComponent (atomOwner ⟨8625,by decide⟩) 134 (⟨94887263,141557760,by decide,by decide⟩ : ℚ) (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8625_0_0v (by simp) n8625_0_0t8
private theorem n8625_0_0j9 : SpanFeatureComponent (atomOwner ⟨8625,by decide⟩) 134 (⟨94887263,141557760,by decide,by decide⟩ : ℚ) (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8625_0_0v (by simp) n8625_0_0t9
private theorem n8625_0_0j4 : SpanFeatureComponent (atomOwner ⟨8625,by decide⟩) 134 (⟨94887263,141557760,by decide,by decide⟩ : ℚ) (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8625_valid endpointValue8626_valid endpointPass8625_4
private theorem n8625_0_0j10 : SpanFeatureComponent (atomOwner ⟨8625,by decide⟩) 134 (⟨94887263,141557760,by decide,by decide⟩ : ℚ) (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8625_valid endpointValue8626_valid endpointPass8625_10
theorem atomReplay8625 : Numerics.SpanFeatureBounds (atomOwner ⟨8625,by decide⟩) (atomSpan ⟨8625,by decide⟩) (atomLeft ⟨8625,by decide⟩) (atomRight ⟨8625,by decide⟩) := by
  have hs : atomSpan ⟨8625,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8625,by decide⟩ = (⟨94887263,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8625,by decide⟩ = (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8625_0_0j0
  · exact n8625_0_0j1
  · exact n8625_0_0j2
  · exact n8625_0_0j3
  · exact n8625_0_0j4
  · exact n8625_0_0j5
  · exact n8625_0_0j6
  · exact n8625_0_0j7
  · exact n8625_0_0j8
  · exact n8625_0_0j9
  · exact n8625_0_0j10
private theorem n8626_0_0j0 : SpanFeatureComponent (atomOwner ⟨8626,by decide⟩) 134 (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8626_0_0v (by simp) n8626_0_0t0
private theorem n8626_0_0j1 : SpanFeatureComponent (atomOwner ⟨8626,by decide⟩) 134 (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8626_0_0v (by simp) n8626_0_0t1
private theorem n8626_0_0j2 : SpanFeatureComponent (atomOwner ⟨8626,by decide⟩) 134 (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8626_0_0v (by simp) n8626_0_0t2
private theorem n8626_0_0j3 : SpanFeatureComponent (atomOwner ⟨8626,by decide⟩) 134 (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8626_0_0v (by simp) n8626_0_0t3
private theorem n8626_0_0j5 : SpanFeatureComponent (atomOwner ⟨8626,by decide⟩) 134 (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8626_0_0v (by simp) n8626_0_0t5
private theorem n8626_0_0j6 : SpanFeatureComponent (atomOwner ⟨8626,by decide⟩) 134 (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8626_0_0v (fun _ => activeSpan134) n8626_0_0t6
private theorem n8626_0_0j7 : SpanFeatureComponent (atomOwner ⟨8626,by decide⟩) 134 (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8626_0_0v (by simp) n8626_0_0t7
private theorem n8626_0_0j8 : SpanFeatureComponent (atomOwner ⟨8626,by decide⟩) 134 (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8626_0_0v (by simp) n8626_0_0t8
private theorem n8626_0_0j9 : SpanFeatureComponent (atomOwner ⟨8626,by decide⟩) 134 (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8626_0_0v (by simp) n8626_0_0t9
private theorem n8626_0_0j4 : SpanFeatureComponent (atomOwner ⟨8626,by decide⟩) 134 (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8626_valid endpointValue8627_valid endpointPass8626_4
private theorem n8626_0_0j10 : SpanFeatureComponent (atomOwner ⟨8626,by decide⟩) 134 (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8626_valid endpointValue8627_valid endpointPass8626_10
theorem atomReplay8626 : Numerics.SpanFeatureBounds (atomOwner ⟨8626,by decide⟩) (atomSpan ⟨8626,by decide⟩) (atomLeft ⟨8626,by decide⟩) (atomRight ⟨8626,by decide⟩) := by
  have hs : atomSpan ⟨8626,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8626,by decide⟩ = (⟨1124598217,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8626,by decide⟩ = (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8626_0_0j0
  · exact n8626_0_0j1
  · exact n8626_0_0j2
  · exact n8626_0_0j3
  · exact n8626_0_0j4
  · exact n8626_0_0j5
  · exact n8626_0_0j6
  · exact n8626_0_0j7
  · exact n8626_0_0j8
  · exact n8626_0_0j9
  · exact n8626_0_0j10
private theorem n8627_0_0j0 : SpanFeatureComponent (atomOwner ⟨8627,by decide⟩) 134 (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8627_0_0v (by simp) n8627_0_0t0
private theorem n8627_0_0j1 : SpanFeatureComponent (atomOwner ⟨8627,by decide⟩) 134 (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8627_0_0v (by simp) n8627_0_0t1
private theorem n8627_0_0j2 : SpanFeatureComponent (atomOwner ⟨8627,by decide⟩) 134 (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8627_0_0v (by simp) n8627_0_0t2
private theorem n8627_0_0j3 : SpanFeatureComponent (atomOwner ⟨8627,by decide⟩) 134 (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8627_0_0v (by simp) n8627_0_0t3
private theorem n8627_0_0j5 : SpanFeatureComponent (atomOwner ⟨8627,by decide⟩) 134 (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8627_0_0v (by simp) n8627_0_0t5
private theorem n8627_0_0j6 : SpanFeatureComponent (atomOwner ⟨8627,by decide⟩) 134 (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8627_0_0v (fun _ => activeSpan134) n8627_0_0t6
private theorem n8627_0_0j7 : SpanFeatureComponent (atomOwner ⟨8627,by decide⟩) 134 (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8627_0_0v (by simp) n8627_0_0t7
private theorem n8627_0_0j8 : SpanFeatureComponent (atomOwner ⟨8627,by decide⟩) 134 (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8627_0_0v (by simp) n8627_0_0t8
private theorem n8627_0_0j9 : SpanFeatureComponent (atomOwner ⟨8627,by decide⟩) 134 (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8627_0_0v (by simp) n8627_0_0t9
private theorem n8627_0_0j4 : SpanFeatureComponent (atomOwner ⟨8627,by decide⟩) 134 (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8627_valid endpointValue8628_valid endpointPass8627_4
private theorem n8627_0_0j10 : SpanFeatureComponent (atomOwner ⟨8627,by decide⟩) 134 (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8627_valid endpointValue8628_valid endpointPass8627_10
theorem atomReplay8627 : Numerics.SpanFeatureBounds (atomOwner ⟨8627,by decide⟩) (atomSpan ⟨8627,by decide⟩) (atomLeft ⟨8627,by decide⟩) (atomRight ⟨8627,by decide⟩) := by
  have hs : atomSpan ⟨8627,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8627,by decide⟩ = (⟨759109529,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8627,by decide⟩ = (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8627_0_0j0
  · exact n8627_0_0j1
  · exact n8627_0_0j2
  · exact n8627_0_0j3
  · exact n8627_0_0j4
  · exact n8627_0_0j5
  · exact n8627_0_0j6
  · exact n8627_0_0j7
  · exact n8627_0_0j8
  · exact n8627_0_0j9
  · exact n8627_0_0j10
private theorem n8628_0_0j0 : SpanFeatureComponent (atomOwner ⟨8628,by decide⟩) 134 (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) (⟨2196531,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8628_0_0v (by simp) n8628_0_0t0
private theorem n8628_0_0j1 : SpanFeatureComponent (atomOwner ⟨8628,by decide⟩) 134 (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) (⟨2196531,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8628_0_0v (by simp) n8628_0_0t1
private theorem n8628_0_0j2 : SpanFeatureComponent (atomOwner ⟨8628,by decide⟩) 134 (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) (⟨2196531,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8628_0_0v (by simp) n8628_0_0t2
private theorem n8628_0_0j3 : SpanFeatureComponent (atomOwner ⟨8628,by decide⟩) 134 (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) (⟨2196531,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8628_0_0v (by simp) n8628_0_0t3
private theorem n8628_0_0j5 : SpanFeatureComponent (atomOwner ⟨8628,by decide⟩) 134 (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) (⟨2196531,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8628_0_0v (by simp) n8628_0_0t5
private theorem n8628_0_0j6 : SpanFeatureComponent (atomOwner ⟨8628,by decide⟩) 134 (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) (⟨2196531,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8628_0_0v (fun _ => activeSpan134) n8628_0_0t6
private theorem n8628_0_0j7 : SpanFeatureComponent (atomOwner ⟨8628,by decide⟩) 134 (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) (⟨2196531,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8628_0_0v (by simp) n8628_0_0t7
private theorem n8628_0_0j8 : SpanFeatureComponent (atomOwner ⟨8628,by decide⟩) 134 (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) (⟨2196531,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8628_0_0v (by simp) n8628_0_0t8
private theorem n8628_0_0j9 : SpanFeatureComponent (atomOwner ⟨8628,by decide⟩) 134 (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) (⟨2196531,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8628_0_0v (by simp) n8628_0_0t9
private theorem n8628_0_0j4 : SpanFeatureComponent (atomOwner ⟨8628,by decide⟩) 134 (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) (⟨2196531,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8628_valid endpointValue8629_valid endpointPass8628_4
private theorem n8628_0_0j10 : SpanFeatureComponent (atomOwner ⟨8628,by decide⟩) 134 (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) (⟨2196531,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8628_valid endpointValue8629_valid endpointPass8628_10
theorem atomReplay8628 : Numerics.SpanFeatureBounds (atomOwner ⟨8628,by decide⟩) (atomSpan ⟨8628,by decide⟩) (atomLeft ⟨8628,by decide⟩) (atomRight ⟨8628,by decide⟩) := by
  have hs : atomSpan ⟨8628,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8628,by decide⟩ = (⟨30364612057,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8628,by decide⟩ = (⟨2196531,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8628_0_0j0
  · exact n8628_0_0j1
  · exact n8628_0_0j2
  · exact n8628_0_0j3
  · exact n8628_0_0j4
  · exact n8628_0_0j5
  · exact n8628_0_0j6
  · exact n8628_0_0j7
  · exact n8628_0_0j8
  · exact n8628_0_0j9
  · exact n8628_0_0j10
private theorem n8629_0_0j0 : SpanFeatureComponent (atomOwner ⟨8629,by decide⟩) 134 (⟨2196531,3276800,by decide,by decide⟩ : ℚ) (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8629_0_0v (by simp) n8629_0_0t0
private theorem n8629_0_0j1 : SpanFeatureComponent (atomOwner ⟨8629,by decide⟩) 134 (⟨2196531,3276800,by decide,by decide⟩ : ℚ) (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8629_0_0v (by simp) n8629_0_0t1
private theorem n8629_0_0j2 : SpanFeatureComponent (atomOwner ⟨8629,by decide⟩) 134 (⟨2196531,3276800,by decide,by decide⟩ : ℚ) (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8629_0_0v (by simp) n8629_0_0t2
private theorem n8629_0_0j3 : SpanFeatureComponent (atomOwner ⟨8629,by decide⟩) 134 (⟨2196531,3276800,by decide,by decide⟩ : ℚ) (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8629_0_0v (by simp) n8629_0_0t3
private theorem n8629_0_0j5 : SpanFeatureComponent (atomOwner ⟨8629,by decide⟩) 134 (⟨2196531,3276800,by decide,by decide⟩ : ℚ) (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8629_0_0v (by simp) n8629_0_0t5
private theorem n8629_0_0j6 : SpanFeatureComponent (atomOwner ⟨8629,by decide⟩) 134 (⟨2196531,3276800,by decide,by decide⟩ : ℚ) (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8629_0_0v (fun _ => activeSpan134) n8629_0_0t6
private theorem n8629_0_0j7 : SpanFeatureComponent (atomOwner ⟨8629,by decide⟩) 134 (⟨2196531,3276800,by decide,by decide⟩ : ℚ) (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8629_0_0v (by simp) n8629_0_0t7
private theorem n8629_0_0j8 : SpanFeatureComponent (atomOwner ⟨8629,by decide⟩) 134 (⟨2196531,3276800,by decide,by decide⟩ : ℚ) (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8629_0_0v (by simp) n8629_0_0t8
private theorem n8629_0_0j9 : SpanFeatureComponent (atomOwner ⟨8629,by decide⟩) 134 (⟨2196531,3276800,by decide,by decide⟩ : ℚ) (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8629_0_0v (by simp) n8629_0_0t9
private theorem n8629_0_0j4 : SpanFeatureComponent (atomOwner ⟨8629,by decide⟩) 134 (⟨2196531,3276800,by decide,by decide⟩ : ℚ) (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8629_valid endpointValue8630_valid endpointPass8629_4
private theorem n8629_0_0j10 : SpanFeatureComponent (atomOwner ⟨8629,by decide⟩) 134 (⟨2196531,3276800,by decide,by decide⟩ : ℚ) (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8629_valid endpointValue8630_valid endpointPass8629_10
theorem atomReplay8629 : Numerics.SpanFeatureBounds (atomOwner ⟨8629,by decide⟩) (atomSpan ⟨8629,by decide⟩) (atomLeft ⟨8629,by decide⟩) (atomRight ⟨8629,by decide⟩) := by
  have hs : atomSpan ⟨8629,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8629,by decide⟩ = (⟨2196531,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8629,by decide⟩ = (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8629_0_0j0
  · exact n8629_0_0j1
  · exact n8629_0_0j2
  · exact n8629_0_0j3
  · exact n8629_0_0j4
  · exact n8629_0_0j5
  · exact n8629_0_0j6
  · exact n8629_0_0j7
  · exact n8629_0_0j8
  · exact n8629_0_0j9
  · exact n8629_0_0j10
private theorem n8630_0_0j0 : SpanFeatureComponent (atomOwner ⟨8630,by decide⟩) 134 (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8630_0_0v (by simp) n8630_0_0t0
private theorem n8630_0_0j1 : SpanFeatureComponent (atomOwner ⟨8630,by decide⟩) 134 (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8630_0_0v (by simp) n8630_0_0t1
private theorem n8630_0_0j2 : SpanFeatureComponent (atomOwner ⟨8630,by decide⟩) 134 (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8630_0_0v (by simp) n8630_0_0t2
private theorem n8630_0_0j3 : SpanFeatureComponent (atomOwner ⟨8630,by decide⟩) 134 (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8630_0_0v (by simp) n8630_0_0t3
private theorem n8630_0_0j5 : SpanFeatureComponent (atomOwner ⟨8630,by decide⟩) 134 (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8630_0_0v (by simp) n8630_0_0t5
private theorem n8630_0_0j6 : SpanFeatureComponent (atomOwner ⟨8630,by decide⟩) 134 (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8630_0_0v (fun _ => activeSpan134) n8630_0_0t6
private theorem n8630_0_0j7 : SpanFeatureComponent (atomOwner ⟨8630,by decide⟩) 134 (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8630_0_0v (by simp) n8630_0_0t7
private theorem n8630_0_0j8 : SpanFeatureComponent (atomOwner ⟨8630,by decide⟩) 134 (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8630_0_0v (by simp) n8630_0_0t8
private theorem n8630_0_0j9 : SpanFeatureComponent (atomOwner ⟨8630,by decide⟩) 134 (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8630_0_0v (by simp) n8630_0_0t9
private theorem n8630_0_0j4 : SpanFeatureComponent (atomOwner ⟨8630,by decide⟩) 134 (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8630_valid endpointValue8631_valid endpointPass8630_4
private theorem n8630_0_0j10 : SpanFeatureComponent (atomOwner ⟨8630,by decide⟩) 134 (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8630_valid endpointValue8631_valid endpointPass8630_10
theorem atomReplay8630 : Numerics.SpanFeatureBounds (atomOwner ⟨8630,by decide⟩) (atomSpan ⟨8630,by decide⟩) (atomLeft ⟨8630,by decide⟩) (atomRight ⟨8630,by decide⟩) := by
  have hs : atomSpan ⟨8630,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8630,by decide⟩ = (⟨6073015723,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8630,by decide⟩ = (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8630_0_0j0
  · exact n8630_0_0j1
  · exact n8630_0_0j2
  · exact n8630_0_0j3
  · exact n8630_0_0j4
  · exact n8630_0_0j5
  · exact n8630_0_0j6
  · exact n8630_0_0j7
  · exact n8630_0_0j8
  · exact n8630_0_0j9
  · exact n8630_0_0j10
private theorem n8631_0_0j0 : SpanFeatureComponent (atomOwner ⟨8631,by decide⟩) 134 (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) (⟨224930011,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8631_0_0v (by simp) n8631_0_0t0
private theorem n8631_0_0j1 : SpanFeatureComponent (atomOwner ⟨8631,by decide⟩) 134 (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) (⟨224930011,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8631_0_0v (by simp) n8631_0_0t1
private theorem n8631_0_0j2 : SpanFeatureComponent (atomOwner ⟨8631,by decide⟩) 134 (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) (⟨224930011,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8631_0_0v (by simp) n8631_0_0t2
private theorem n8631_0_0j3 : SpanFeatureComponent (atomOwner ⟨8631,by decide⟩) 134 (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) (⟨224930011,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8631_0_0v (by simp) n8631_0_0t3
private theorem n8631_0_0j5 : SpanFeatureComponent (atomOwner ⟨8631,by decide⟩) 134 (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) (⟨224930011,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8631_0_0v (by simp) n8631_0_0t5
private theorem n8631_0_0j6 : SpanFeatureComponent (atomOwner ⟨8631,by decide⟩) 134 (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) (⟨224930011,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8631_0_0v (fun _ => activeSpan134) n8631_0_0t6
private theorem n8631_0_0j7 : SpanFeatureComponent (atomOwner ⟨8631,by decide⟩) 134 (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) (⟨224930011,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8631_0_0v (by simp) n8631_0_0t7
private theorem n8631_0_0j8 : SpanFeatureComponent (atomOwner ⟨8631,by decide⟩) 134 (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) (⟨224930011,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8631_0_0v (by simp) n8631_0_0t8
private theorem n8631_0_0j9 : SpanFeatureComponent (atomOwner ⟨8631,by decide⟩) 134 (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) (⟨224930011,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8631_0_0v (by simp) n8631_0_0t9
private theorem n8631_0_0j4 : SpanFeatureComponent (atomOwner ⟨8631,by decide⟩) 134 (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) (⟨224930011,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8631_valid endpointValue8632_valid endpointPass8631_4
private theorem n8631_0_0j10 : SpanFeatureComponent (atomOwner ⟨8631,by decide⟩) 134 (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) (⟨224930011,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8631_valid endpointValue8632_valid endpointPass8631_10
theorem atomReplay8631 : Numerics.SpanFeatureBounds (atomOwner ⟨8631,by decide⟩) (atomSpan ⟨8631,by decide⟩) (atomLeft ⟨8631,by decide⟩) (atomRight ⟨8631,by decide⟩) := by
  have hs : atomSpan ⟨8631,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8631,by decide⟩ = (⟨3795664283,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8631,by decide⟩ = (⟨224930011,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8631_0_0j0
  · exact n8631_0_0j1
  · exact n8631_0_0j2
  · exact n8631_0_0j3
  · exact n8631_0_0j4
  · exact n8631_0_0j5
  · exact n8631_0_0j6
  · exact n8631_0_0j7
  · exact n8631_0_0j8
  · exact n8631_0_0j9
  · exact n8631_0_0j10
private theorem n8632_0_0j0 : SpanFeatureComponent (atomOwner ⟨8632,by decide⟩) 134 (⟨224930011,335544320,by decide,by decide⟩ : ℚ) (⟨474465473,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8632_0_0v (by simp) n8632_0_0t0
private theorem n8632_0_0j1 : SpanFeatureComponent (atomOwner ⟨8632,by decide⟩) 134 (⟨224930011,335544320,by decide,by decide⟩ : ℚ) (⟨474465473,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8632_0_0v (by simp) n8632_0_0t1
private theorem n8632_0_0j2 : SpanFeatureComponent (atomOwner ⟨8632,by decide⟩) 134 (⟨224930011,335544320,by decide,by decide⟩ : ℚ) (⟨474465473,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8632_0_0v (by simp) n8632_0_0t2
private theorem n8632_0_0j3 : SpanFeatureComponent (atomOwner ⟨8632,by decide⟩) 134 (⟨224930011,335544320,by decide,by decide⟩ : ℚ) (⟨474465473,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8632_0_0v (by simp) n8632_0_0t3
private theorem n8632_0_0j5 : SpanFeatureComponent (atomOwner ⟨8632,by decide⟩) 134 (⟨224930011,335544320,by decide,by decide⟩ : ℚ) (⟨474465473,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8632_0_0v (by simp) n8632_0_0t5
private theorem n8632_0_0j6 : SpanFeatureComponent (atomOwner ⟨8632,by decide⟩) 134 (⟨224930011,335544320,by decide,by decide⟩ : ℚ) (⟨474465473,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8632_0_0v (fun _ => activeSpan134) n8632_0_0t6
private theorem n8632_0_0j7 : SpanFeatureComponent (atomOwner ⟨8632,by decide⟩) 134 (⟨224930011,335544320,by decide,by decide⟩ : ℚ) (⟨474465473,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8632_0_0v (by simp) n8632_0_0t7
private theorem n8632_0_0j8 : SpanFeatureComponent (atomOwner ⟨8632,by decide⟩) 134 (⟨224930011,335544320,by decide,by decide⟩ : ℚ) (⟨474465473,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8632_0_0v (by simp) n8632_0_0t8
private theorem n8632_0_0j9 : SpanFeatureComponent (atomOwner ⟨8632,by decide⟩) 134 (⟨224930011,335544320,by decide,by decide⟩ : ℚ) (⟨474465473,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8632_0_0v (by simp) n8632_0_0t9
private theorem n8632_0_0j4 : SpanFeatureComponent (atomOwner ⟨8632,by decide⟩) 134 (⟨224930011,335544320,by decide,by decide⟩ : ℚ) (⟨474465473,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8632_valid endpointValue8633_valid endpointPass8632_4
private theorem n8632_0_0j10 : SpanFeatureComponent (atomOwner ⟨8632,by decide⟩) 134 (⟨224930011,335544320,by decide,by decide⟩ : ℚ) (⟨474465473,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8632_valid endpointValue8633_valid endpointPass8632_10
theorem atomReplay8632 : Numerics.SpanFeatureBounds (atomOwner ⟨8632,by decide⟩) (atomSpan ⟨8632,by decide⟩) (atomLeft ⟨8632,by decide⟩) (atomRight ⟨8632,by decide⟩) := by
  have hs : atomSpan ⟨8632,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8632,by decide⟩ = (⟨224930011,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8632,by decide⟩ = (⟨474465473,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8632_0_0j0
  · exact n8632_0_0j1
  · exact n8632_0_0j2
  · exact n8632_0_0j3
  · exact n8632_0_0j4
  · exact n8632_0_0j5
  · exact n8632_0_0j6
  · exact n8632_0_0j7
  · exact n8632_0_0j8
  · exact n8632_0_0j9
  · exact n8632_0_0j10
private theorem n8633_0_0j0 : SpanFeatureComponent (atomOwner ⟨8633,by decide⟩) 134 (⟨474465473,707788800,by decide,by decide⟩ : ℚ) (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8633_0_0v (by simp) n8633_0_0t0
private theorem n8633_0_0j1 : SpanFeatureComponent (atomOwner ⟨8633,by decide⟩) 134 (⟨474465473,707788800,by decide,by decide⟩ : ℚ) (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8633_0_0v (by simp) n8633_0_0t1
private theorem n8633_0_0j2 : SpanFeatureComponent (atomOwner ⟨8633,by decide⟩) 134 (⟨474465473,707788800,by decide,by decide⟩ : ℚ) (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8633_0_0v (by simp) n8633_0_0t2
private theorem n8633_0_0j3 : SpanFeatureComponent (atomOwner ⟨8633,by decide⟩) 134 (⟨474465473,707788800,by decide,by decide⟩ : ℚ) (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8633_0_0v (by simp) n8633_0_0t3
private theorem n8633_0_0j5 : SpanFeatureComponent (atomOwner ⟨8633,by decide⟩) 134 (⟨474465473,707788800,by decide,by decide⟩ : ℚ) (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8633_0_0v (by simp) n8633_0_0t5
private theorem n8633_0_0j6 : SpanFeatureComponent (atomOwner ⟨8633,by decide⟩) 134 (⟨474465473,707788800,by decide,by decide⟩ : ℚ) (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8633_0_0v (fun _ => activeSpan134) n8633_0_0t6
private theorem n8633_0_0j7 : SpanFeatureComponent (atomOwner ⟨8633,by decide⟩) 134 (⟨474465473,707788800,by decide,by decide⟩ : ℚ) (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8633_0_0v (by simp) n8633_0_0t7
private theorem n8633_0_0j8 : SpanFeatureComponent (atomOwner ⟨8633,by decide⟩) 134 (⟨474465473,707788800,by decide,by decide⟩ : ℚ) (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8633_0_0v (by simp) n8633_0_0t8
private theorem n8633_0_0j9 : SpanFeatureComponent (atomOwner ⟨8633,by decide⟩) 134 (⟨474465473,707788800,by decide,by decide⟩ : ℚ) (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8633_0_0v (by simp) n8633_0_0t9
private theorem n8633_0_0j4 : SpanFeatureComponent (atomOwner ⟨8633,by decide⟩) 134 (⟨474465473,707788800,by decide,by decide⟩ : ℚ) (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8633_valid endpointValue8634_valid endpointPass8633_4
private theorem n8633_0_0j10 : SpanFeatureComponent (atomOwner ⟨8633,by decide⟩) 134 (⟨474465473,707788800,by decide,by decide⟩ : ℚ) (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8633_valid endpointValue8634_valid endpointPass8633_10
theorem atomReplay8633 : Numerics.SpanFeatureBounds (atomOwner ⟨8633,by decide⟩) (atomSpan ⟨8633,by decide⟩) (atomLeft ⟨8633,by decide⟩) (atomRight ⟨8633,by decide⟩) := by
  have hs : atomSpan ⟨8633,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8633,by decide⟩ = (⟨474465473,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8633,by decide⟩ = (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8633_0_0j0
  · exact n8633_0_0j1
  · exact n8633_0_0j2
  · exact n8633_0_0j3
  · exact n8633_0_0j4
  · exact n8633_0_0j5
  · exact n8633_0_0j6
  · exact n8633_0_0j7
  · exact n8633_0_0j8
  · exact n8633_0_0j9
  · exact n8633_0_0j10
private theorem n8634_0_0j0 : SpanFeatureComponent (atomOwner ⟨8634,by decide⟩) 134 (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) (⟨28116919,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8634_0_0v (by simp) n8634_0_0t0
private theorem n8634_0_0j1 : SpanFeatureComponent (atomOwner ⟨8634,by decide⟩) 134 (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) (⟨28116919,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8634_0_0v (by simp) n8634_0_0t1
private theorem n8634_0_0j2 : SpanFeatureComponent (atomOwner ⟨8634,by decide⟩) 134 (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) (⟨28116919,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8634_0_0v (by simp) n8634_0_0t2
private theorem n8634_0_0j3 : SpanFeatureComponent (atomOwner ⟨8634,by decide⟩) 134 (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) (⟨28116919,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8634_0_0v (by simp) n8634_0_0t3
private theorem n8634_0_0j5 : SpanFeatureComponent (atomOwner ⟨8634,by decide⟩) 134 (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) (⟨28116919,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8634_0_0v (by simp) n8634_0_0t5
private theorem n8634_0_0j6 : SpanFeatureComponent (atomOwner ⟨8634,by decide⟩) 134 (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) (⟨28116919,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8634_0_0v (fun _ => activeSpan134) n8634_0_0t6
private theorem n8634_0_0j7 : SpanFeatureComponent (atomOwner ⟨8634,by decide⟩) 134 (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) (⟨28116919,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8634_0_0v (by simp) n8634_0_0t7
private theorem n8634_0_0j8 : SpanFeatureComponent (atomOwner ⟨8634,by decide⟩) 134 (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) (⟨28116919,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8634_0_0v (by simp) n8634_0_0t8
private theorem n8634_0_0j9 : SpanFeatureComponent (atomOwner ⟨8634,by decide⟩) 134 (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) (⟨28116919,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8634_0_0v (by simp) n8634_0_0t9
private theorem n8634_0_0j4 : SpanFeatureComponent (atomOwner ⟨8634,by decide⟩) 134 (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) (⟨28116919,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8634_valid endpointValue8635_valid endpointPass8634_4
private theorem n8634_0_0j10 : SpanFeatureComponent (atomOwner ⟨8634,by decide⟩) 134 (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) (⟨28116919,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8634_valid endpointValue8635_valid endpointPass8634_10
theorem atomReplay8634 : Numerics.SpanFeatureBounds (atomOwner ⟨8634,by decide⟩) (atomSpan ⟨8634,by decide⟩) (atomLeft ⟨8634,by decide⟩) (atomRight ⟨8634,by decide⟩) := by
  have hs : atomSpan ⟨8634,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8634,by decide⟩ = (⟨30366030619,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8634,by decide⟩ = (⟨28116919,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8634_0_0j0
  · exact n8634_0_0j1
  · exact n8634_0_0j2
  · exact n8634_0_0j3
  · exact n8634_0_0j4
  · exact n8634_0_0j5
  · exact n8634_0_0j6
  · exact n8634_0_0j7
  · exact n8634_0_0j8
  · exact n8634_0_0j9
  · exact n8634_0_0j10
private theorem n8635_0_0j0 : SpanFeatureComponent (atomOwner ⟨8635,by decide⟩) 134 (⟨28116919,41943040,by decide,by decide⟩ : ℚ) (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8635_0_0v (by simp) n8635_0_0t0
private theorem n8635_0_0j1 : SpanFeatureComponent (atomOwner ⟨8635,by decide⟩) 134 (⟨28116919,41943040,by decide,by decide⟩ : ℚ) (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8635_0_0v (by simp) n8635_0_0t1
private theorem n8635_0_0j2 : SpanFeatureComponent (atomOwner ⟨8635,by decide⟩) 134 (⟨28116919,41943040,by decide,by decide⟩ : ℚ) (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8635_0_0v (by simp) n8635_0_0t2
private theorem n8635_0_0j3 : SpanFeatureComponent (atomOwner ⟨8635,by decide⟩) 134 (⟨28116919,41943040,by decide,by decide⟩ : ℚ) (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8635_0_0v (by simp) n8635_0_0t3
private theorem n8635_0_0j5 : SpanFeatureComponent (atomOwner ⟨8635,by decide⟩) 134 (⟨28116919,41943040,by decide,by decide⟩ : ℚ) (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8635_0_0v (by simp) n8635_0_0t5
private theorem n8635_0_0j6 : SpanFeatureComponent (atomOwner ⟨8635,by decide⟩) 134 (⟨28116919,41943040,by decide,by decide⟩ : ℚ) (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8635_0_0v (fun _ => activeSpan134) n8635_0_0t6
private theorem n8635_0_0j7 : SpanFeatureComponent (atomOwner ⟨8635,by decide⟩) 134 (⟨28116919,41943040,by decide,by decide⟩ : ℚ) (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8635_0_0v (by simp) n8635_0_0t7
private theorem n8635_0_0j8 : SpanFeatureComponent (atomOwner ⟨8635,by decide⟩) 134 (⟨28116919,41943040,by decide,by decide⟩ : ℚ) (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8635_0_0v (by simp) n8635_0_0t8
private theorem n8635_0_0j9 : SpanFeatureComponent (atomOwner ⟨8635,by decide⟩) 134 (⟨28116919,41943040,by decide,by decide⟩ : ℚ) (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8635_0_0v (by simp) n8635_0_0t9
private theorem n8635_0_0j4 : SpanFeatureComponent (atomOwner ⟨8635,by decide⟩) 134 (⟨28116919,41943040,by decide,by decide⟩ : ℚ) (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8635_valid endpointValue8636_valid endpointPass8635_4
private theorem n8635_0_0j10 : SpanFeatureComponent (atomOwner ⟨8635,by decide⟩) 134 (⟨28116919,41943040,by decide,by decide⟩ : ℚ) (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8635_valid endpointValue8636_valid endpointPass8635_10
theorem atomReplay8635 : Numerics.SpanFeatureBounds (atomOwner ⟨8635,by decide⟩) (atomSpan ⟨8635,by decide⟩) (atomLeft ⟨8635,by decide⟩) (atomRight ⟨8635,by decide⟩) := by
  have hs : atomSpan ⟨8635,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8635,by decide⟩ = (⟨28116919,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8635,by decide⟩ = (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8635_0_0j0
  · exact n8635_0_0j1
  · exact n8635_0_0j2
  · exact n8635_0_0j3
  · exact n8635_0_0j4
  · exact n8635_0_0j5
  · exact n8635_0_0j6
  · exact n8635_0_0j7
  · exact n8635_0_0j8
  · exact n8635_0_0j9
  · exact n8635_0_0j10
private theorem n8636_0_0j0 : SpanFeatureComponent (atomOwner ⟨8636,by decide⟩) 134 (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) (⟨181,270,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8636_0_0v (by simp) n8636_0_0t0
private theorem n8636_0_0j1 : SpanFeatureComponent (atomOwner ⟨8636,by decide⟩) 134 (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) (⟨181,270,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8636_0_0v (by simp) n8636_0_0t1
private theorem n8636_0_0j2 : SpanFeatureComponent (atomOwner ⟨8636,by decide⟩) 134 (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) (⟨181,270,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8636_0_0v (by simp) n8636_0_0t2
private theorem n8636_0_0j3 : SpanFeatureComponent (atomOwner ⟨8636,by decide⟩) 134 (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) (⟨181,270,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8636_0_0v (by simp) n8636_0_0t3
private theorem n8636_0_0j5 : SpanFeatureComponent (atomOwner ⟨8636,by decide⟩) 134 (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) (⟨181,270,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8636_0_0v (by simp) n8636_0_0t5
private theorem n8636_0_0j6 : SpanFeatureComponent (atomOwner ⟨8636,by decide⟩) 134 (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) (⟨181,270,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8636_0_0v (fun _ => activeSpan134) n8636_0_0t6
private theorem n8636_0_0j7 : SpanFeatureComponent (atomOwner ⟨8636,by decide⟩) 134 (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) (⟨181,270,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8636_0_0v (by simp) n8636_0_0t7
private theorem n8636_0_0j8 : SpanFeatureComponent (atomOwner ⟨8636,by decide⟩) 134 (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) (⟨181,270,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8636_0_0v (by simp) n8636_0_0t8
private theorem n8636_0_0j9 : SpanFeatureComponent (atomOwner ⟨8636,by decide⟩) 134 (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) (⟨181,270,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8636_0_0v (by simp) n8636_0_0t9
private theorem n8636_0_0j4 : SpanFeatureComponent (atomOwner ⟨8636,by decide⟩) 134 (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) (⟨181,270,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8636_valid endpointValue8637_valid endpointPass8636_4
private theorem n8636_0_0j10 : SpanFeatureComponent (atomOwner ⟨8636,by decide⟩) 134 (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) (⟨181,270,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8636_valid endpointValue8637_valid endpointPass8636_10
theorem atomReplay8636 : Numerics.SpanFeatureBounds (atomOwner ⟨8636,by decide⟩) (atomSpan ⟨8636,by decide⟩) (atomLeft ⟨8636,by decide⟩) (atomRight ⟨8636,by decide⟩) := by
  have hs : atomSpan ⟨8636,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8636,by decide⟩ = (⟨30366515969,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8636,by decide⟩ = (⟨181,270,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8636_0_0j0
  · exact n8636_0_0j1
  · exact n8636_0_0j2
  · exact n8636_0_0j3
  · exact n8636_0_0j4
  · exact n8636_0_0j5
  · exact n8636_0_0j6
  · exact n8636_0_0j7
  · exact n8636_0_0j8
  · exact n8636_0_0j9
  · exact n8636_0_0j10
private theorem n8637_0_0j0 : SpanFeatureComponent (atomOwner ⟨8637,by decide⟩) 134 (⟨181,270,by decide,by decide⟩ : ℚ) (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8637_0_0v (by simp) n8637_0_0t0
private theorem n8637_0_0j1 : SpanFeatureComponent (atomOwner ⟨8637,by decide⟩) 134 (⟨181,270,by decide,by decide⟩ : ℚ) (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8637_0_0v (by simp) n8637_0_0t1
private theorem n8637_0_0j2 : SpanFeatureComponent (atomOwner ⟨8637,by decide⟩) 134 (⟨181,270,by decide,by decide⟩ : ℚ) (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8637_0_0v (by simp) n8637_0_0t2
private theorem n8637_0_0j3 : SpanFeatureComponent (atomOwner ⟨8637,by decide⟩) 134 (⟨181,270,by decide,by decide⟩ : ℚ) (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8637_0_0v (by simp) n8637_0_0t3
private theorem n8637_0_0j5 : SpanFeatureComponent (atomOwner ⟨8637,by decide⟩) 134 (⟨181,270,by decide,by decide⟩ : ℚ) (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8637_0_0v (by simp) n8637_0_0t5
private theorem n8637_0_0j6 : SpanFeatureComponent (atomOwner ⟨8637,by decide⟩) 134 (⟨181,270,by decide,by decide⟩ : ℚ) (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8637_0_0v (fun _ => activeSpan134) n8637_0_0t6
private theorem n8637_0_0j7 : SpanFeatureComponent (atomOwner ⟨8637,by decide⟩) 134 (⟨181,270,by decide,by decide⟩ : ℚ) (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8637_0_0v (by simp) n8637_0_0t7
private theorem n8637_0_0j8 : SpanFeatureComponent (atomOwner ⟨8637,by decide⟩) 134 (⟨181,270,by decide,by decide⟩ : ℚ) (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8637_0_0v (by simp) n8637_0_0t8
private theorem n8637_0_0j9 : SpanFeatureComponent (atomOwner ⟨8637,by decide⟩) 134 (⟨181,270,by decide,by decide⟩ : ℚ) (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8637_0_0v (by simp) n8637_0_0t9
private theorem n8637_0_0j4 : SpanFeatureComponent (atomOwner ⟨8637,by decide⟩) 134 (⟨181,270,by decide,by decide⟩ : ℚ) (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8637_valid endpointValue8638_valid endpointPass8637_4
private theorem n8637_0_0j10 : SpanFeatureComponent (atomOwner ⟨8637,by decide⟩) 134 (⟨181,270,by decide,by decide⟩ : ℚ) (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8637_valid endpointValue8638_valid endpointPass8637_10
theorem atomReplay8637 : Numerics.SpanFeatureBounds (atomOwner ⟨8637,by decide⟩) (atomSpan ⟨8637,by decide⟩) (atomLeft ⟨8637,by decide⟩) (atomRight ⟨8637,by decide⟩) := by
  have hs : atomSpan ⟨8637,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8637,by decide⟩ = (⟨181,270,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8637,by decide⟩ = (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8637_0_0j0
  · exact n8637_0_0j1
  · exact n8637_0_0j2
  · exact n8637_0_0j3
  · exact n8637_0_0j4
  · exact n8637_0_0j5
  · exact n8637_0_0j6
  · exact n8637_0_0j7
  · exact n8637_0_0j8
  · exact n8637_0_0j9
  · exact n8637_0_0j10
private theorem n8638_0_0j0 : SpanFeatureComponent (atomOwner ⟨8638,by decide⟩) 134 (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8638_0_0v (by simp) n8638_0_0t0
private theorem n8638_0_0j1 : SpanFeatureComponent (atomOwner ⟨8638,by decide⟩) 134 (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8638_0_0v (by simp) n8638_0_0t1
private theorem n8638_0_0j2 : SpanFeatureComponent (atomOwner ⟨8638,by decide⟩) 134 (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8638_0_0v (by simp) n8638_0_0t2
private theorem n8638_0_0j3 : SpanFeatureComponent (atomOwner ⟨8638,by decide⟩) 134 (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8638_0_0v (by simp) n8638_0_0t3
private theorem n8638_0_0j5 : SpanFeatureComponent (atomOwner ⟨8638,by decide⟩) 134 (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8638_0_0v (by simp) n8638_0_0t5
private theorem n8638_0_0j6 : SpanFeatureComponent (atomOwner ⟨8638,by decide⟩) 134 (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8638_0_0v (fun _ => activeSpan134) n8638_0_0t6
private theorem n8638_0_0j7 : SpanFeatureComponent (atomOwner ⟨8638,by decide⟩) 134 (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8638_0_0v (by simp) n8638_0_0t7
private theorem n8638_0_0j8 : SpanFeatureComponent (atomOwner ⟨8638,by decide⟩) 134 (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8638_0_0v (by simp) n8638_0_0t8
private theorem n8638_0_0j9 : SpanFeatureComponent (atomOwner ⟨8638,by decide⟩) 134 (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8638_0_0v (by simp) n8638_0_0t9
private theorem n8638_0_0j4 : SpanFeatureComponent (atomOwner ⟨8638,by decide⟩) 134 (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8638_valid endpointValue8639_valid endpointPass8638_4
private theorem n8638_0_0j10 : SpanFeatureComponent (atomOwner ⟨8638,by decide⟩) 134 (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8638_valid endpointValue8639_valid endpointPass8638_10
theorem atomReplay8638 : Numerics.SpanFeatureBounds (atomOwner ⟨8638,by decide⟩) (atomSpan ⟨8638,by decide⟩) (atomLeft ⟨8638,by decide⟩) (atomRight ⟨8638,by decide⟩) := by
  have hs : atomSpan ⟨8638,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8638,by decide⟩ = (⟨1124703981,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8638,by decide⟩ = (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8638_0_0j0
  · exact n8638_0_0j1
  · exact n8638_0_0j2
  · exact n8638_0_0j3
  · exact n8638_0_0j4
  · exact n8638_0_0j5
  · exact n8638_0_0j6
  · exact n8638_0_0j7
  · exact n8638_0_0j8
  · exact n8638_0_0j9
  · exact n8638_0_0j10
private theorem n8639_0_0j0 : SpanFeatureComponent (atomOwner ⟨8639,by decide⟩) 134 (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8639_0_0v (by simp) n8639_0_0t0
private theorem n8639_0_0j1 : SpanFeatureComponent (atomOwner ⟨8639,by decide⟩) 134 (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8639_0_0v (by simp) n8639_0_0t1
private theorem n8639_0_0j2 : SpanFeatureComponent (atomOwner ⟨8639,by decide⟩) 134 (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8639_0_0v (by simp) n8639_0_0t2
private theorem n8639_0_0j3 : SpanFeatureComponent (atomOwner ⟨8639,by decide⟩) 134 (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8639_0_0v (by simp) n8639_0_0t3
private theorem n8639_0_0j5 : SpanFeatureComponent (atomOwner ⟨8639,by decide⟩) 134 (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8639_0_0v (by simp) n8639_0_0t5
private theorem n8639_0_0j6 : SpanFeatureComponent (atomOwner ⟨8639,by decide⟩) 134 (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8639_0_0v (fun _ => activeSpan134) n8639_0_0t6
private theorem n8639_0_0j7 : SpanFeatureComponent (atomOwner ⟨8639,by decide⟩) 134 (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8639_0_0v (by simp) n8639_0_0t7
private theorem n8639_0_0j8 : SpanFeatureComponent (atomOwner ⟨8639,by decide⟩) 134 (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8639_0_0v (by simp) n8639_0_0t8
private theorem n8639_0_0j9 : SpanFeatureComponent (atomOwner ⟨8639,by decide⟩) 134 (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8639_0_0v (by simp) n8639_0_0t9
private theorem n8639_0_0j4 : SpanFeatureComponent (atomOwner ⟨8639,by decide⟩) 134 (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8639_valid endpointValue8640_valid endpointPass8639_4
private theorem n8639_0_0j10 : SpanFeatureComponent (atomOwner ⟨8639,by decide⟩) 134 (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8639_valid endpointValue8640_valid endpointPass8639_10
theorem atomReplay8639 : Numerics.SpanFeatureBounds (atomOwner ⟨8639,by decide⟩) (atomSpan ⟨8639,by decide⟩) (atomLeft ⟨8639,by decide⟩) (atomRight ⟨8639,by decide⟩) := by
  have hs : atomSpan ⟨8639,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8639,by decide⟩ = (⟨3795906943,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8639,by decide⟩ = (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8639_0_0j0
  · exact n8639_0_0j1
  · exact n8639_0_0j2
  · exact n8639_0_0j3
  · exact n8639_0_0j4
  · exact n8639_0_0j5
  · exact n8639_0_0j6
  · exact n8639_0_0j7
  · exact n8639_0_0j8
  · exact n8639_0_0j9
  · exact n8639_0_0j10

theorem replayPart269 : CoversIndices AtomReplayed 8608 8640 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8608 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8608
  · intro h
    exact atomReplay8609
  · intro h
    exact atomReplay8610
  · intro h
    exact atomReplay8611
  · intro h
    exact atomReplay8612
  · intro h
    exact atomReplay8613
  · intro h
    exact atomReplay8614
  · intro h
    exact atomReplay8615
  · intro h
    exact atomReplay8616
  · intro h
    exact atomReplay8617
  · intro h
    exact atomReplay8618
  · intro h
    exact atomReplay8619
  · intro h
    exact atomReplay8620
  · intro h
    exact atomReplay8621
  · intro h
    exact atomReplay8622
  · intro h
    exact atomReplay8623
  · intro h
    exact atomReplay8624
  · intro h
    exact atomReplay8625
  · intro h
    exact atomReplay8626
  · intro h
    exact atomReplay8627
  · intro h
    exact atomReplay8628
  · intro h
    exact atomReplay8629
  · intro h
    exact atomReplay8630
  · intro h
    exact atomReplay8631
  · intro h
    exact atomReplay8632
  · intro h
    exact atomReplay8633
  · intro h
    exact atomReplay8634
  · intro h
    exact atomReplay8635
  · intro h
    exact atomReplay8636
  · intro h
    exact atomReplay8637
  · intro h
    exact atomReplay8638
  · intro h
    exact atomReplay8639
end Frankl.CertificateFeature
