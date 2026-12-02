import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part080
import Frankl.CertificateFeatureReplay.Part078
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2560_0_0j0 : SpanFeatureComponent (atomOwner ⟨2560,by decide⟩) 124 (⟨140763029,226492416,by decide,by decide⟩ : ℚ) (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2560_0_0v (by simp) n2560_0_0t0
private theorem n2560_0_0j1 : SpanFeatureComponent (atomOwner ⟨2560,by decide⟩) 124 (⟨140763029,226492416,by decide,by decide⟩ : ℚ) (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2560_0_0v (by simp) n2560_0_0t1
private theorem n2560_0_0j2 : SpanFeatureComponent (atomOwner ⟨2560,by decide⟩) 124 (⟨140763029,226492416,by decide,by decide⟩ : ℚ) (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2560_0_0v (by simp) n2560_0_0t2
private theorem n2560_0_0j3 : SpanFeatureComponent (atomOwner ⟨2560,by decide⟩) 124 (⟨140763029,226492416,by decide,by decide⟩ : ℚ) (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2560_0_0v (by simp) n2560_0_0t3
private theorem n2560_0_0j5 : SpanFeatureComponent (atomOwner ⟨2560,by decide⟩) 124 (⟨140763029,226492416,by decide,by decide⟩ : ℚ) (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2560_0_0v (by simp) n2560_0_0t5
private theorem n2560_0_0j6 : SpanFeatureComponent (atomOwner ⟨2560,by decide⟩) 124 (⟨140763029,226492416,by decide,by decide⟩ : ℚ) (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2560_0_0v (fun _ => activeSpan124) n2560_0_0t6
private theorem n2560_0_0j7 : SpanFeatureComponent (atomOwner ⟨2560,by decide⟩) 124 (⟨140763029,226492416,by decide,by decide⟩ : ℚ) (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2560_0_0v (by simp) n2560_0_0t7
private theorem n2560_0_0j8 : SpanFeatureComponent (atomOwner ⟨2560,by decide⟩) 124 (⟨140763029,226492416,by decide,by decide⟩ : ℚ) (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2560_0_0v (by simp) n2560_0_0t8
private theorem n2560_0_0j9 : SpanFeatureComponent (atomOwner ⟨2560,by decide⟩) 124 (⟨140763029,226492416,by decide,by decide⟩ : ℚ) (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2560_0_0v (by simp) n2560_0_0t9
private theorem n2560_0_0j4 : SpanFeatureComponent (atomOwner ⟨2560,by decide⟩) 124 (⟨140763029,226492416,by decide,by decide⟩ : ℚ) (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2560_valid endpointValue2561_valid endpointPass2560_4
private theorem n2560_0_0j10 : SpanFeatureComponent (atomOwner ⟨2560,by decide⟩) 124 (⟨140763029,226492416,by decide,by decide⟩ : ℚ) (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2560_valid endpointValue2561_valid endpointPass2560_10
theorem atomReplay2560 : Numerics.SpanFeatureBounds (atomOwner ⟨2560,by decide⟩) (atomSpan ⟨2560,by decide⟩) (atomLeft ⟨2560,by decide⟩) (atomRight ⟨2560,by decide⟩) := by
  have hs : atomSpan ⟨2560,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2560,by decide⟩ = (⟨140763029,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2560,by decide⟩ = (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2560_0_0j0
  · exact n2560_0_0j1
  · exact n2560_0_0j2
  · exact n2560_0_0j3
  · exact n2560_0_0j4
  · exact n2560_0_0j5
  · exact n2560_0_0j6
  · exact n2560_0_0j7
  · exact n2560_0_0j8
  · exact n2560_0_0j9
  · exact n2560_0_0j10
private theorem n2561_0_0j0 : SpanFeatureComponent (atomOwner ⟨2561,by decide⟩) 124 (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) (⟨54987157,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2561_0_0v (by simp) n2561_0_0t0
private theorem n2561_0_0j1 : SpanFeatureComponent (atomOwner ⟨2561,by decide⟩) 124 (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) (⟨54987157,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2561_0_0v (by simp) n2561_0_0t1
private theorem n2561_0_0j2 : SpanFeatureComponent (atomOwner ⟨2561,by decide⟩) 124 (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) (⟨54987157,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2561_0_0v (by simp) n2561_0_0t2
private theorem n2561_0_0j3 : SpanFeatureComponent (atomOwner ⟨2561,by decide⟩) 124 (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) (⟨54987157,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2561_0_0v (by simp) n2561_0_0t3
private theorem n2561_0_0j5 : SpanFeatureComponent (atomOwner ⟨2561,by decide⟩) 124 (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) (⟨54987157,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2561_0_0v (by simp) n2561_0_0t5
private theorem n2561_0_0j6 : SpanFeatureComponent (atomOwner ⟨2561,by decide⟩) 124 (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) (⟨54987157,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2561_0_0v (fun _ => activeSpan124) n2561_0_0t6
private theorem n2561_0_0j7 : SpanFeatureComponent (atomOwner ⟨2561,by decide⟩) 124 (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) (⟨54987157,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2561_0_0v (by simp) n2561_0_0t7
private theorem n2561_0_0j8 : SpanFeatureComponent (atomOwner ⟨2561,by decide⟩) 124 (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) (⟨54987157,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2561_0_0v (by simp) n2561_0_0t8
private theorem n2561_0_0j9 : SpanFeatureComponent (atomOwner ⟨2561,by decide⟩) 124 (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) (⟨54987157,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2561_0_0v (by simp) n2561_0_0t9
private theorem n2561_0_0j4 : SpanFeatureComponent (atomOwner ⟨2561,by decide⟩) 124 (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) (⟨54987157,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2561_valid endpointValue2562_valid endpointPass2561_4
private theorem n2561_0_0j10 : SpanFeatureComponent (atomOwner ⟨2561,by decide⟩) 124 (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) (⟨54987157,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2561_valid endpointValue2562_valid endpointPass2561_10
theorem atomReplay2561 : Numerics.SpanFeatureBounds (atomOwner ⟨2561,by decide⟩) (atomSpan ⟨2561,by decide⟩) (atomLeft ⟨2561,by decide⟩) (atomRight ⟨2561,by decide⟩) := by
  have hs : atomSpan ⟨2561,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2561,by decide⟩ = (⟨1042704251,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2561,by decide⟩ = (⟨54987157,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2561_0_0j0
  · exact n2561_0_0j1
  · exact n2561_0_0j2
  · exact n2561_0_0j3
  · exact n2561_0_0j4
  · exact n2561_0_0j5
  · exact n2561_0_0j6
  · exact n2561_0_0j7
  · exact n2561_0_0j8
  · exact n2561_0_0j9
  · exact n2561_0_0j10
private theorem n2562_0_0j0 : SpanFeatureComponent (atomOwner ⟨2562,by decide⟩) 124 (⟨54987157,88473600,by decide,by decide⟩ : ℚ) (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2562_0_0v (by simp) n2562_0_0t0
private theorem n2562_0_0j1 : SpanFeatureComponent (atomOwner ⟨2562,by decide⟩) 124 (⟨54987157,88473600,by decide,by decide⟩ : ℚ) (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2562_0_0v (by simp) n2562_0_0t1
private theorem n2562_0_0j2 : SpanFeatureComponent (atomOwner ⟨2562,by decide⟩) 124 (⟨54987157,88473600,by decide,by decide⟩ : ℚ) (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2562_0_0v (by simp) n2562_0_0t2
private theorem n2562_0_0j3 : SpanFeatureComponent (atomOwner ⟨2562,by decide⟩) 124 (⟨54987157,88473600,by decide,by decide⟩ : ℚ) (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2562_0_0v (by simp) n2562_0_0t3
private theorem n2562_0_0j5 : SpanFeatureComponent (atomOwner ⟨2562,by decide⟩) 124 (⟨54987157,88473600,by decide,by decide⟩ : ℚ) (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2562_0_0v (by simp) n2562_0_0t5
private theorem n2562_0_0j6 : SpanFeatureComponent (atomOwner ⟨2562,by decide⟩) 124 (⟨54987157,88473600,by decide,by decide⟩ : ℚ) (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2562_0_0v (fun _ => activeSpan124) n2562_0_0t6
private theorem n2562_0_0j7 : SpanFeatureComponent (atomOwner ⟨2562,by decide⟩) 124 (⟨54987157,88473600,by decide,by decide⟩ : ℚ) (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2562_0_0v (by simp) n2562_0_0t7
private theorem n2562_0_0j8 : SpanFeatureComponent (atomOwner ⟨2562,by decide⟩) 124 (⟨54987157,88473600,by decide,by decide⟩ : ℚ) (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2562_0_0v (by simp) n2562_0_0t8
private theorem n2562_0_0j9 : SpanFeatureComponent (atomOwner ⟨2562,by decide⟩) 124 (⟨54987157,88473600,by decide,by decide⟩ : ℚ) (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2562_0_0v (by simp) n2562_0_0t9
private theorem n2562_0_0j4 : SpanFeatureComponent (atomOwner ⟨2562,by decide⟩) 124 (⟨54987157,88473600,by decide,by decide⟩ : ℚ) (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2562_valid endpointValue2563_valid endpointPass2562_4
private theorem n2562_0_0j10 : SpanFeatureComponent (atomOwner ⟨2562,by decide⟩) 124 (⟨54987157,88473600,by decide,by decide⟩ : ℚ) (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2562_valid endpointValue2563_valid endpointPass2562_10
theorem atomReplay2562 : Numerics.SpanFeatureBounds (atomOwner ⟨2562,by decide⟩) (atomSpan ⟨2562,by decide⟩) (atomLeft ⟨2562,by decide⟩) (atomRight ⟨2562,by decide⟩) := by
  have hs : atomSpan ⟨2562,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2562,by decide⟩ = (⟨54987157,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2562,by decide⟩ = (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2562_0_0j0
  · exact n2562_0_0j1
  · exact n2562_0_0j2
  · exact n2562_0_0j3
  · exact n2562_0_0j4
  · exact n2562_0_0j5
  · exact n2562_0_0j6
  · exact n2562_0_0j7
  · exact n2562_0_0j8
  · exact n2562_0_0j9
  · exact n2562_0_0j10
private theorem n2563_0_0j0 : SpanFeatureComponent (atomOwner ⟨2563,by decide⟩) 124 (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) (⟨130343729,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2563_0_0v (by simp) n2563_0_0t0
private theorem n2563_0_0j1 : SpanFeatureComponent (atomOwner ⟨2563,by decide⟩) 124 (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) (⟨130343729,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2563_0_0v (by simp) n2563_0_0t1
private theorem n2563_0_0j2 : SpanFeatureComponent (atomOwner ⟨2563,by decide⟩) 124 (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) (⟨130343729,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2563_0_0v (by simp) n2563_0_0t2
private theorem n2563_0_0j3 : SpanFeatureComponent (atomOwner ⟨2563,by decide⟩) 124 (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) (⟨130343729,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2563_0_0v (by simp) n2563_0_0t3
private theorem n2563_0_0j5 : SpanFeatureComponent (atomOwner ⟨2563,by decide⟩) 124 (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) (⟨130343729,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2563_0_0v (by simp) n2563_0_0t5
private theorem n2563_0_0j6 : SpanFeatureComponent (atomOwner ⟨2563,by decide⟩) 124 (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) (⟨130343729,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2563_0_0v (fun _ => activeSpan124) n2563_0_0t6
private theorem n2563_0_0j7 : SpanFeatureComponent (atomOwner ⟨2563,by decide⟩) 124 (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) (⟨130343729,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2563_0_0v (by simp) n2563_0_0t7
private theorem n2563_0_0j8 : SpanFeatureComponent (atomOwner ⟨2563,by decide⟩) 124 (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) (⟨130343729,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2563_0_0v (by simp) n2563_0_0t8
private theorem n2563_0_0j9 : SpanFeatureComponent (atomOwner ⟨2563,by decide⟩) 124 (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) (⟨130343729,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2563_0_0v (by simp) n2563_0_0t9
private theorem n2563_0_0j4 : SpanFeatureComponent (atomOwner ⟨2563,by decide⟩) 124 (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) (⟨130343729,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2563_valid endpointValue2564_valid endpointPass2563_4
private theorem n2563_0_0j10 : SpanFeatureComponent (atomOwner ⟨2563,by decide⟩) 124 (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) (⟨130343729,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2563_valid endpointValue2564_valid endpointPass2563_10
theorem atomReplay2563 : Numerics.SpanFeatureBounds (atomOwner ⟨2563,by decide⟩) (atomSpan ⟨2563,by decide⟩) (atomLeft ⟨2563,by decide⟩) (atomRight ⟨2563,by decide⟩) := by
  have hs : atomSpan ⟨2563,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2563,by decide⟩ = (⟨5630766923,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2563,by decide⟩ = (⟨130343729,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2563_0_0j0
  · exact n2563_0_0j1
  · exact n2563_0_0j2
  · exact n2563_0_0j3
  · exact n2563_0_0j4
  · exact n2563_0_0j5
  · exact n2563_0_0j6
  · exact n2563_0_0j7
  · exact n2563_0_0j8
  · exact n2563_0_0j9
  · exact n2563_0_0j10
private theorem n2564_0_0j0 : SpanFeatureComponent (atomOwner ⟨2564,by decide⟩) 124 (⟨130343729,209715200,by decide,by decide⟩ : ℚ) (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2564_0_0v (by simp) n2564_0_0t0
private theorem n2564_0_0j1 : SpanFeatureComponent (atomOwner ⟨2564,by decide⟩) 124 (⟨130343729,209715200,by decide,by decide⟩ : ℚ) (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2564_0_0v (by simp) n2564_0_0t1
private theorem n2564_0_0j2 : SpanFeatureComponent (atomOwner ⟨2564,by decide⟩) 124 (⟨130343729,209715200,by decide,by decide⟩ : ℚ) (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2564_0_0v (by simp) n2564_0_0t2
private theorem n2564_0_0j3 : SpanFeatureComponent (atomOwner ⟨2564,by decide⟩) 124 (⟨130343729,209715200,by decide,by decide⟩ : ℚ) (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2564_0_0v (by simp) n2564_0_0t3
private theorem n2564_0_0j5 : SpanFeatureComponent (atomOwner ⟨2564,by decide⟩) 124 (⟨130343729,209715200,by decide,by decide⟩ : ℚ) (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2564_0_0v (by simp) n2564_0_0t5
private theorem n2564_0_0j6 : SpanFeatureComponent (atomOwner ⟨2564,by decide⟩) 124 (⟨130343729,209715200,by decide,by decide⟩ : ℚ) (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2564_0_0v (fun _ => activeSpan124) n2564_0_0t6
private theorem n2564_0_0j7 : SpanFeatureComponent (atomOwner ⟨2564,by decide⟩) 124 (⟨130343729,209715200,by decide,by decide⟩ : ℚ) (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2564_0_0v (by simp) n2564_0_0t7
private theorem n2564_0_0j8 : SpanFeatureComponent (atomOwner ⟨2564,by decide⟩) 124 (⟨130343729,209715200,by decide,by decide⟩ : ℚ) (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2564_0_0v (by simp) n2564_0_0t8
private theorem n2564_0_0j9 : SpanFeatureComponent (atomOwner ⟨2564,by decide⟩) 124 (⟨130343729,209715200,by decide,by decide⟩ : ℚ) (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2564_0_0v (by simp) n2564_0_0t9
private theorem n2564_0_0j4 : SpanFeatureComponent (atomOwner ⟨2564,by decide⟩) 124 (⟨130343729,209715200,by decide,by decide⟩ : ℚ) (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2564_valid endpointValue2565_valid endpointPass2564_4
private theorem n2564_0_0j10 : SpanFeatureComponent (atomOwner ⟨2564,by decide⟩) 124 (⟨130343729,209715200,by decide,by decide⟩ : ℚ) (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2564_valid endpointValue2565_valid endpointPass2564_10
theorem atomReplay2564 : Numerics.SpanFeatureBounds (atomOwner ⟨2564,by decide⟩) (atomSpan ⟨2564,by decide⟩) (atomLeft ⟨2564,by decide⟩) (atomRight ⟨2564,by decide⟩) := by
  have hs : atomSpan ⟨2564,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2564,by decide⟩ = (⟨130343729,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2564,by decide⟩ = (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2564_0_0j0
  · exact n2564_0_0j1
  · exact n2564_0_0j2
  · exact n2564_0_0j3
  · exact n2564_0_0j4
  · exact n2564_0_0j5
  · exact n2564_0_0j6
  · exact n2564_0_0j7
  · exact n2564_0_0j8
  · exact n2564_0_0j9
  · exact n2564_0_0j10
private theorem n2565_0_0j0 : SpanFeatureComponent (atomOwner ⟨2565,by decide⟩) 124 (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) (⟨439922953,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2565_0_0v (by simp) n2565_0_0t0
private theorem n2565_0_0j1 : SpanFeatureComponent (atomOwner ⟨2565,by decide⟩) 124 (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) (⟨439922953,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2565_0_0v (by simp) n2565_0_0t1
private theorem n2565_0_0j2 : SpanFeatureComponent (atomOwner ⟨2565,by decide⟩) 124 (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) (⟨439922953,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2565_0_0v (by simp) n2565_0_0t2
private theorem n2565_0_0j3 : SpanFeatureComponent (atomOwner ⟨2565,by decide⟩) 124 (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) (⟨439922953,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2565_0_0v (by simp) n2565_0_0t3
private theorem n2565_0_0j5 : SpanFeatureComponent (atomOwner ⟨2565,by decide⟩) 124 (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) (⟨439922953,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2565_0_0v (by simp) n2565_0_0t5
private theorem n2565_0_0j6 : SpanFeatureComponent (atomOwner ⟨2565,by decide⟩) 124 (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) (⟨439922953,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2565_0_0v (fun _ => activeSpan124) n2565_0_0t6
private theorem n2565_0_0j7 : SpanFeatureComponent (atomOwner ⟨2565,by decide⟩) 124 (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) (⟨439922953,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2565_0_0v (by simp) n2565_0_0t7
private theorem n2565_0_0j8 : SpanFeatureComponent (atomOwner ⟨2565,by decide⟩) 124 (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) (⟨439922953,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2565_0_0v (by simp) n2565_0_0t8
private theorem n2565_0_0j9 : SpanFeatureComponent (atomOwner ⟨2565,by decide⟩) 124 (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) (⟨439922953,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2565_0_0v (by simp) n2565_0_0t9
private theorem n2565_0_0j4 : SpanFeatureComponent (atomOwner ⟨2565,by decide⟩) 124 (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) (⟨439922953,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2565_valid endpointValue2566_valid endpointPass2565_4
private theorem n2565_0_0j10 : SpanFeatureComponent (atomOwner ⟨2565,by decide⟩) 124 (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) (⟨439922953,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2565_valid endpointValue2566_valid endpointPass2565_10
theorem atomReplay2565 : Numerics.SpanFeatureBounds (atomOwner ⟨2565,by decide⟩) (atomSpan ⟨2565,by decide⟩) (atomLeft ⟨2565,by decide⟩) (atomRight ⟨2565,by decide⟩) := by
  have hs : atomSpan ⟨2565,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2565,by decide⟩ = (⟨1126186277,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2565,by decide⟩ = (⟨439922953,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2565_0_0j0
  · exact n2565_0_0j1
  · exact n2565_0_0j2
  · exact n2565_0_0j3
  · exact n2565_0_0j4
  · exact n2565_0_0j5
  · exact n2565_0_0j6
  · exact n2565_0_0j7
  · exact n2565_0_0j8
  · exact n2565_0_0j9
  · exact n2565_0_0j10
private theorem n2566_0_0j0 : SpanFeatureComponent (atomOwner ⟨2566,by decide⟩) 124 (⟨439922953,707788800,by decide,by decide⟩ : ℚ) (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2566_0_0v (by simp) n2566_0_0t0
private theorem n2566_0_0j1 : SpanFeatureComponent (atomOwner ⟨2566,by decide⟩) 124 (⟨439922953,707788800,by decide,by decide⟩ : ℚ) (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2566_0_0v (by simp) n2566_0_0t1
private theorem n2566_0_0j2 : SpanFeatureComponent (atomOwner ⟨2566,by decide⟩) 124 (⟨439922953,707788800,by decide,by decide⟩ : ℚ) (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2566_0_0v (by simp) n2566_0_0t2
private theorem n2566_0_0j3 : SpanFeatureComponent (atomOwner ⟨2566,by decide⟩) 124 (⟨439922953,707788800,by decide,by decide⟩ : ℚ) (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2566_0_0v (by simp) n2566_0_0t3
private theorem n2566_0_0j5 : SpanFeatureComponent (atomOwner ⟨2566,by decide⟩) 124 (⟨439922953,707788800,by decide,by decide⟩ : ℚ) (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2566_0_0v (by simp) n2566_0_0t5
private theorem n2566_0_0j6 : SpanFeatureComponent (atomOwner ⟨2566,by decide⟩) 124 (⟨439922953,707788800,by decide,by decide⟩ : ℚ) (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2566_0_0v (fun _ => activeSpan124) n2566_0_0t6
private theorem n2566_0_0j7 : SpanFeatureComponent (atomOwner ⟨2566,by decide⟩) 124 (⟨439922953,707788800,by decide,by decide⟩ : ℚ) (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2566_0_0v (by simp) n2566_0_0t7
private theorem n2566_0_0j8 : SpanFeatureComponent (atomOwner ⟨2566,by decide⟩) 124 (⟨439922953,707788800,by decide,by decide⟩ : ℚ) (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2566_0_0v (by simp) n2566_0_0t8
private theorem n2566_0_0j9 : SpanFeatureComponent (atomOwner ⟨2566,by decide⟩) 124 (⟨439922953,707788800,by decide,by decide⟩ : ℚ) (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2566_0_0v (by simp) n2566_0_0t9
private theorem n2566_0_0j4 : SpanFeatureComponent (atomOwner ⟨2566,by decide⟩) 124 (⟨439922953,707788800,by decide,by decide⟩ : ℚ) (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2566_valid endpointValue2567_valid endpointPass2566_4
private theorem n2566_0_0j10 : SpanFeatureComponent (atomOwner ⟨2566,by decide⟩) 124 (⟨439922953,707788800,by decide,by decide⟩ : ℚ) (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2566_valid endpointValue2567_valid endpointPass2566_10
theorem atomReplay2566 : Numerics.SpanFeatureBounds (atomOwner ⟨2566,by decide⟩) (atomSpan ⟨2566,by decide⟩) (atomLeft ⟨2566,by decide⟩) (atomRight ⟨2566,by decide⟩) := by
  have hs : atomSpan ⟨2566,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2566,by decide⟩ = (⟨439922953,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2566,by decide⟩ = (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2566_0_0j0
  · exact n2566_0_0j1
  · exact n2566_0_0j2
  · exact n2566_0_0j3
  · exact n2566_0_0j4
  · exact n2566_0_0j5
  · exact n2566_0_0j6
  · exact n2566_0_0j7
  · exact n2566_0_0j8
  · exact n2566_0_0j9
  · exact n2566_0_0j10
private theorem n2567_0_0j0 : SpanFeatureComponent (atomOwner ⟨2567,by decide⟩) 124 (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2567_0_0v (by simp) n2567_0_0t0
private theorem n2567_0_0j1 : SpanFeatureComponent (atomOwner ⟨2567,by decide⟩) 124 (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2567_0_0v (by simp) n2567_0_0t1
private theorem n2567_0_0j2 : SpanFeatureComponent (atomOwner ⟨2567,by decide⟩) 124 (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2567_0_0v (by simp) n2567_0_0t2
private theorem n2567_0_0j3 : SpanFeatureComponent (atomOwner ⟨2567,by decide⟩) 124 (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2567_0_0v (by simp) n2567_0_0t3
private theorem n2567_0_0j5 : SpanFeatureComponent (atomOwner ⟨2567,by decide⟩) 124 (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2567_0_0v (by simp) n2567_0_0t5
private theorem n2567_0_0j6 : SpanFeatureComponent (atomOwner ⟨2567,by decide⟩) 124 (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2567_0_0v (fun _ => activeSpan124) n2567_0_0t6
private theorem n2567_0_0j7 : SpanFeatureComponent (atomOwner ⟨2567,by decide⟩) 124 (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2567_0_0v (by simp) n2567_0_0t7
private theorem n2567_0_0j8 : SpanFeatureComponent (atomOwner ⟨2567,by decide⟩) 124 (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2567_0_0v (by simp) n2567_0_0t8
private theorem n2567_0_0j9 : SpanFeatureComponent (atomOwner ⟨2567,by decide⟩) 124 (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2567_0_0v (by simp) n2567_0_0t9
private theorem n2567_0_0j4 : SpanFeatureComponent (atomOwner ⟨2567,by decide⟩) 124 (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2567_valid endpointValue2568_valid endpointPass2567_4
private theorem n2567_0_0j10 : SpanFeatureComponent (atomOwner ⟨2567,by decide⟩) 124 (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2567_valid endpointValue2568_valid endpointPass2567_10
theorem atomReplay2567 : Numerics.SpanFeatureBounds (atomOwner ⟨2567,by decide⟩) (atomSpan ⟨2567,by decide⟩) (atomLeft ⟨2567,by decide⟩) (atomRight ⟨2567,by decide⟩) := by
  have hs : atomSpan ⟨2567,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2567,by decide⟩ = (⟨1042795617,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2567,by decide⟩ = (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2567_0_0j0
  · exact n2567_0_0j1
  · exact n2567_0_0j2
  · exact n2567_0_0j3
  · exact n2567_0_0j4
  · exact n2567_0_0j5
  · exact n2567_0_0j6
  · exact n2567_0_0j7
  · exact n2567_0_0j8
  · exact n2567_0_0j9
  · exact n2567_0_0j10
private theorem n2568_0_0j0 : SpanFeatureComponent (atomOwner ⟨2568,by decide⟩) 124 (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2568_0_0v (by simp) n2568_0_0t0
private theorem n2568_0_0j1 : SpanFeatureComponent (atomOwner ⟨2568,by decide⟩) 124 (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2568_0_0v (by simp) n2568_0_0t1
private theorem n2568_0_0j2 : SpanFeatureComponent (atomOwner ⟨2568,by decide⟩) 124 (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2568_0_0v (by simp) n2568_0_0t2
private theorem n2568_0_0j3 : SpanFeatureComponent (atomOwner ⟨2568,by decide⟩) 124 (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2568_0_0v (by simp) n2568_0_0t3
private theorem n2568_0_0j5 : SpanFeatureComponent (atomOwner ⟨2568,by decide⟩) 124 (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2568_0_0v (by simp) n2568_0_0t5
private theorem n2568_0_0j6 : SpanFeatureComponent (atomOwner ⟨2568,by decide⟩) 124 (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2568_0_0v (fun _ => activeSpan124) n2568_0_0t6
private theorem n2568_0_0j7 : SpanFeatureComponent (atomOwner ⟨2568,by decide⟩) 124 (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2568_0_0v (by simp) n2568_0_0t7
private theorem n2568_0_0j8 : SpanFeatureComponent (atomOwner ⟨2568,by decide⟩) 124 (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2568_0_0v (by simp) n2568_0_0t8
private theorem n2568_0_0j9 : SpanFeatureComponent (atomOwner ⟨2568,by decide⟩) 124 (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2568_0_0v (by simp) n2568_0_0t9
private theorem n2568_0_0j4 : SpanFeatureComponent (atomOwner ⟨2568,by decide⟩) 124 (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2568_valid endpointValue2569_valid endpointPass2568_4
private theorem n2568_0_0j10 : SpanFeatureComponent (atomOwner ⟨2568,by decide⟩) 124 (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2568_valid endpointValue2569_valid endpointPass2568_10
theorem atomReplay2568 : Numerics.SpanFeatureBounds (atomOwner ⟨2568,by decide⟩) (atomSpan ⟨2568,by decide⟩) (atomLeft ⟨2568,by decide⟩) (atomRight ⟨2568,by decide⟩) := by
  have hs : atomSpan ⟨2568,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2568,by decide⟩ = (⟨703897373,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2568,by decide⟩ = (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2568_0_0j0
  · exact n2568_0_0j1
  · exact n2568_0_0j2
  · exact n2568_0_0j3
  · exact n2568_0_0j4
  · exact n2568_0_0j5
  · exact n2568_0_0j6
  · exact n2568_0_0j7
  · exact n2568_0_0j8
  · exact n2568_0_0j9
  · exact n2568_0_0j10
private theorem n2569_0_0j0 : SpanFeatureComponent (atomOwner ⟨2569,by decide⟩) 124 (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) (⟨1273,2048,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2569_0_0v (by simp) n2569_0_0t0
private theorem n2569_0_0j1 : SpanFeatureComponent (atomOwner ⟨2569,by decide⟩) 124 (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) (⟨1273,2048,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2569_0_0v (by simp) n2569_0_0t1
private theorem n2569_0_0j2 : SpanFeatureComponent (atomOwner ⟨2569,by decide⟩) 124 (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) (⟨1273,2048,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2569_0_0v (by simp) n2569_0_0t2
private theorem n2569_0_0j3 : SpanFeatureComponent (atomOwner ⟨2569,by decide⟩) 124 (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) (⟨1273,2048,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2569_0_0v (by simp) n2569_0_0t3
private theorem n2569_0_0j5 : SpanFeatureComponent (atomOwner ⟨2569,by decide⟩) 124 (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) (⟨1273,2048,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2569_0_0v (by simp) n2569_0_0t5
private theorem n2569_0_0j6 : SpanFeatureComponent (atomOwner ⟨2569,by decide⟩) 124 (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) (⟨1273,2048,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2569_0_0v (fun _ => activeSpan124) n2569_0_0t6
private theorem n2569_0_0j7 : SpanFeatureComponent (atomOwner ⟨2569,by decide⟩) 124 (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) (⟨1273,2048,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2569_0_0v (by simp) n2569_0_0t7
private theorem n2569_0_0j8 : SpanFeatureComponent (atomOwner ⟨2569,by decide⟩) 124 (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) (⟨1273,2048,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2569_0_0v (by simp) n2569_0_0t8
private theorem n2569_0_0j9 : SpanFeatureComponent (atomOwner ⟨2569,by decide⟩) 124 (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) (⟨1273,2048,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2569_0_0v (by simp) n2569_0_0t9
private theorem n2569_0_0j4 : SpanFeatureComponent (atomOwner ⟨2569,by decide⟩) 124 (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) (⟨1273,2048,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2569_valid endpointValue2570_valid endpointPass2569_4
private theorem n2569_0_0j10 : SpanFeatureComponent (atomOwner ⟨2569,by decide⟩) 124 (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) (⟨1273,2048,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2569_valid endpointValue2570_valid endpointPass2569_10
theorem atomReplay2569 : Numerics.SpanFeatureBounds (atomOwner ⟨2569,by decide⟩) (atomSpan ⟨2569,by decide⟩) (atomLeft ⟨2569,by decide⟩) (atomRight ⟨2569,by decide⟩) := by
  have hs : atomSpan ⟨2569,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2569,by decide⟩ = (⟨28156308769,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2569,by decide⟩ = (⟨1273,2048,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2569_0_0j0
  · exact n2569_0_0j1
  · exact n2569_0_0j2
  · exact n2569_0_0j3
  · exact n2569_0_0j4
  · exact n2569_0_0j5
  · exact n2569_0_0j6
  · exact n2569_0_0j7
  · exact n2569_0_0j8
  · exact n2569_0_0j9
  · exact n2569_0_0j10
private theorem n2570_0_0j0 : SpanFeatureComponent (atomOwner ⟨2570,by decide⟩) 124 (⟨1273,2048,by decide,by decide⟩ : ℚ) (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2570_0_0v (by simp) n2570_0_0t0
private theorem n2570_0_0j1 : SpanFeatureComponent (atomOwner ⟨2570,by decide⟩) 124 (⟨1273,2048,by decide,by decide⟩ : ℚ) (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2570_0_0v (by simp) n2570_0_0t1
private theorem n2570_0_0j2 : SpanFeatureComponent (atomOwner ⟨2570,by decide⟩) 124 (⟨1273,2048,by decide,by decide⟩ : ℚ) (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2570_0_0v (by simp) n2570_0_0t2
private theorem n2570_0_0j3 : SpanFeatureComponent (atomOwner ⟨2570,by decide⟩) 124 (⟨1273,2048,by decide,by decide⟩ : ℚ) (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2570_0_0v (by simp) n2570_0_0t3
private theorem n2570_0_0j5 : SpanFeatureComponent (atomOwner ⟨2570,by decide⟩) 124 (⟨1273,2048,by decide,by decide⟩ : ℚ) (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2570_0_0v (by simp) n2570_0_0t5
private theorem n2570_0_0j6 : SpanFeatureComponent (atomOwner ⟨2570,by decide⟩) 124 (⟨1273,2048,by decide,by decide⟩ : ℚ) (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2570_0_0v (fun _ => activeSpan124) n2570_0_0t6
private theorem n2570_0_0j7 : SpanFeatureComponent (atomOwner ⟨2570,by decide⟩) 124 (⟨1273,2048,by decide,by decide⟩ : ℚ) (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2570_0_0v (by simp) n2570_0_0t7
private theorem n2570_0_0j8 : SpanFeatureComponent (atomOwner ⟨2570,by decide⟩) 124 (⟨1273,2048,by decide,by decide⟩ : ℚ) (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2570_0_0v (by simp) n2570_0_0t8
private theorem n2570_0_0j9 : SpanFeatureComponent (atomOwner ⟨2570,by decide⟩) 124 (⟨1273,2048,by decide,by decide⟩ : ℚ) (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2570_0_0v (by simp) n2570_0_0t9
private theorem n2570_0_0j4 : SpanFeatureComponent (atomOwner ⟨2570,by decide⟩) 124 (⟨1273,2048,by decide,by decide⟩ : ℚ) (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2570_valid endpointValue2571_valid endpointPass2570_4
private theorem n2570_0_0j10 : SpanFeatureComponent (atomOwner ⟨2570,by decide⟩) 124 (⟨1273,2048,by decide,by decide⟩ : ℚ) (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2570_valid endpointValue2571_valid endpointPass2570_10
theorem atomReplay2570 : Numerics.SpanFeatureBounds (atomOwner ⟨2570,by decide⟩) (atomSpan ⟨2570,by decide⟩) (atomLeft ⟨2570,by decide⟩) (atomRight ⟨2570,by decide⟩) := by
  have hs : atomSpan ⟨2570,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2570,by decide⟩ = (⟨1273,2048,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2570,by decide⟩ = (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2570_0_0j0
  · exact n2570_0_0j1
  · exact n2570_0_0j2
  · exact n2570_0_0j3
  · exact n2570_0_0j4
  · exact n2570_0_0j5
  · exact n2570_0_0j6
  · exact n2570_0_0j7
  · exact n2570_0_0j8
  · exact n2570_0_0j9
  · exact n2570_0_0j10
private theorem n2571_0_0j0 : SpanFeatureComponent (atomOwner ⟨2571,by decide⟩) 124 (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2571_0_0v (by simp) n2571_0_0t0
private theorem n2571_0_0j1 : SpanFeatureComponent (atomOwner ⟨2571,by decide⟩) 124 (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2571_0_0v (by simp) n2571_0_0t1
private theorem n2571_0_0j2 : SpanFeatureComponent (atomOwner ⟨2571,by decide⟩) 124 (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2571_0_0v (by simp) n2571_0_0t2
private theorem n2571_0_0j3 : SpanFeatureComponent (atomOwner ⟨2571,by decide⟩) 124 (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2571_0_0v (by simp) n2571_0_0t3
private theorem n2571_0_0j5 : SpanFeatureComponent (atomOwner ⟨2571,by decide⟩) 124 (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2571_0_0v (by simp) n2571_0_0t5
private theorem n2571_0_0j6 : SpanFeatureComponent (atomOwner ⟨2571,by decide⟩) 124 (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2571_0_0v (fun _ => activeSpan124) n2571_0_0t6
private theorem n2571_0_0j7 : SpanFeatureComponent (atomOwner ⟨2571,by decide⟩) 124 (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2571_0_0v (by simp) n2571_0_0t7
private theorem n2571_0_0j8 : SpanFeatureComponent (atomOwner ⟨2571,by decide⟩) 124 (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2571_0_0v (by simp) n2571_0_0t8
private theorem n2571_0_0j9 : SpanFeatureComponent (atomOwner ⟨2571,by decide⟩) 124 (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2571_0_0v (by simp) n2571_0_0t9
private theorem n2571_0_0j4 : SpanFeatureComponent (atomOwner ⟨2571,by decide⟩) 124 (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2571_valid endpointValue2572_valid endpointPass2571_4
private theorem n2571_0_0j10 : SpanFeatureComponent (atomOwner ⟨2571,by decide⟩) 124 (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2571_valid endpointValue2572_valid endpointPass2571_10
theorem atomReplay2571 : Numerics.SpanFeatureBounds (atomOwner ⟨2571,by decide⟩) (atomSpan ⟨2571,by decide⟩) (atomLeft ⟨2571,by decide⟩) (atomRight ⟨2571,by decide⟩) := by
  have hs : atomSpan ⟨2571,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2571,by decide⟩ = (⟨28157138207,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2571,by decide⟩ = (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2571_0_0j0
  · exact n2571_0_0j1
  · exact n2571_0_0j2
  · exact n2571_0_0j3
  · exact n2571_0_0j4
  · exact n2571_0_0j5
  · exact n2571_0_0j6
  · exact n2571_0_0j7
  · exact n2571_0_0j8
  · exact n2571_0_0j9
  · exact n2571_0_0j10
private theorem n2572_0_0j0 : SpanFeatureComponent (atomOwner ⟨2572,by decide⟩) 124 (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) (⟨41715511,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2572_0_0v (by simp) n2572_0_0t0
private theorem n2572_0_0j1 : SpanFeatureComponent (atomOwner ⟨2572,by decide⟩) 124 (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) (⟨41715511,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2572_0_0v (by simp) n2572_0_0t1
private theorem n2572_0_0j2 : SpanFeatureComponent (atomOwner ⟨2572,by decide⟩) 124 (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) (⟨41715511,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2572_0_0v (by simp) n2572_0_0t2
private theorem n2572_0_0j3 : SpanFeatureComponent (atomOwner ⟨2572,by decide⟩) 124 (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) (⟨41715511,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2572_0_0v (by simp) n2572_0_0t3
private theorem n2572_0_0j5 : SpanFeatureComponent (atomOwner ⟨2572,by decide⟩) 124 (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) (⟨41715511,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2572_0_0v (by simp) n2572_0_0t5
private theorem n2572_0_0j6 : SpanFeatureComponent (atomOwner ⟨2572,by decide⟩) 124 (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) (⟨41715511,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2572_0_0v (fun _ => activeSpan124) n2572_0_0t6
private theorem n2572_0_0j7 : SpanFeatureComponent (atomOwner ⟨2572,by decide⟩) 124 (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) (⟨41715511,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2572_0_0v (by simp) n2572_0_0t7
private theorem n2572_0_0j8 : SpanFeatureComponent (atomOwner ⟨2572,by decide⟩) 124 (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) (⟨41715511,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2572_0_0v (by simp) n2572_0_0t8
private theorem n2572_0_0j9 : SpanFeatureComponent (atomOwner ⟨2572,by decide⟩) 124 (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) (⟨41715511,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2572_0_0v (by simp) n2572_0_0t9
private theorem n2572_0_0j4 : SpanFeatureComponent (atomOwner ⟨2572,by decide⟩) 124 (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) (⟨41715511,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2572_valid endpointValue2573_valid endpointPass2572_4
private theorem n2572_0_0j10 : SpanFeatureComponent (atomOwner ⟨2572,by decide⟩) 124 (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) (⟨41715511,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2572_valid endpointValue2573_valid endpointPass2572_10
theorem atomReplay2572 : Numerics.SpanFeatureBounds (atomOwner ⟨2572,by decide⟩) (atomSpan ⟨2572,by decide⟩) (atomLeft ⟨2572,by decide⟩) (atomRight ⟨2572,by decide⟩) := by
  have hs : atomSpan ⟨2572,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2572,by decide⟩ = (⟨3519694223,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2572,by decide⟩ = (⟨41715511,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2572_0_0j0
  · exact n2572_0_0j1
  · exact n2572_0_0j2
  · exact n2572_0_0j3
  · exact n2572_0_0j4
  · exact n2572_0_0j5
  · exact n2572_0_0j6
  · exact n2572_0_0j7
  · exact n2572_0_0j8
  · exact n2572_0_0j9
  · exact n2572_0_0j10
private theorem n2573_0_0j0 : SpanFeatureComponent (atomOwner ⟨2573,by decide⟩) 124 (⟨41715511,67108864,by decide,by decide⟩ : ℚ) (⟨439974791,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2573_0_0v (by simp) n2573_0_0t0
private theorem n2573_0_0j1 : SpanFeatureComponent (atomOwner ⟨2573,by decide⟩) 124 (⟨41715511,67108864,by decide,by decide⟩ : ℚ) (⟨439974791,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2573_0_0v (by simp) n2573_0_0t1
private theorem n2573_0_0j2 : SpanFeatureComponent (atomOwner ⟨2573,by decide⟩) 124 (⟨41715511,67108864,by decide,by decide⟩ : ℚ) (⟨439974791,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2573_0_0v (by simp) n2573_0_0t2
private theorem n2573_0_0j3 : SpanFeatureComponent (atomOwner ⟨2573,by decide⟩) 124 (⟨41715511,67108864,by decide,by decide⟩ : ℚ) (⟨439974791,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2573_0_0v (by simp) n2573_0_0t3
private theorem n2573_0_0j5 : SpanFeatureComponent (atomOwner ⟨2573,by decide⟩) 124 (⟨41715511,67108864,by decide,by decide⟩ : ℚ) (⟨439974791,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2573_0_0v (by simp) n2573_0_0t5
private theorem n2573_0_0j6 : SpanFeatureComponent (atomOwner ⟨2573,by decide⟩) 124 (⟨41715511,67108864,by decide,by decide⟩ : ℚ) (⟨439974791,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2573_0_0v (fun _ => activeSpan124) n2573_0_0t6
private theorem n2573_0_0j7 : SpanFeatureComponent (atomOwner ⟨2573,by decide⟩) 124 (⟨41715511,67108864,by decide,by decide⟩ : ℚ) (⟨439974791,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2573_0_0v (by simp) n2573_0_0t7
private theorem n2573_0_0j8 : SpanFeatureComponent (atomOwner ⟨2573,by decide⟩) 124 (⟨41715511,67108864,by decide,by decide⟩ : ℚ) (⟨439974791,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2573_0_0v (by simp) n2573_0_0t8
private theorem n2573_0_0j9 : SpanFeatureComponent (atomOwner ⟨2573,by decide⟩) 124 (⟨41715511,67108864,by decide,by decide⟩ : ℚ) (⟨439974791,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2573_0_0v (by simp) n2573_0_0t9
private theorem n2573_0_0j4 : SpanFeatureComponent (atomOwner ⟨2573,by decide⟩) 124 (⟨41715511,67108864,by decide,by decide⟩ : ℚ) (⟨439974791,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2573_valid endpointValue2574_valid endpointPass2573_4
private theorem n2573_0_0j10 : SpanFeatureComponent (atomOwner ⟨2573,by decide⟩) 124 (⟨41715511,67108864,by decide,by decide⟩ : ℚ) (⟨439974791,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2573_valid endpointValue2574_valid endpointPass2573_10
theorem atomReplay2573 : Numerics.SpanFeatureBounds (atomOwner ⟨2573,by decide⟩) (atomSpan ⟨2573,by decide⟩) (atomLeft ⟨2573,by decide⟩) (atomRight ⟨2573,by decide⟩) := by
  have hs : atomSpan ⟨2573,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2573,by decide⟩ = (⟨41715511,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2573,by decide⟩ = (⟨439974791,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2573_0_0j0
  · exact n2573_0_0j1
  · exact n2573_0_0j2
  · exact n2573_0_0j3
  · exact n2573_0_0j4
  · exact n2573_0_0j5
  · exact n2573_0_0j6
  · exact n2573_0_0j7
  · exact n2573_0_0j8
  · exact n2573_0_0j9
  · exact n2573_0_0j10
private theorem n2574_0_0j0 : SpanFeatureComponent (atomOwner ⟨2574,by decide⟩) 124 (⟨439974791,707788800,by decide,by decide⟩ : ℚ) (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2574_0_0v (by simp) n2574_0_0t0
private theorem n2574_0_0j1 : SpanFeatureComponent (atomOwner ⟨2574,by decide⟩) 124 (⟨439974791,707788800,by decide,by decide⟩ : ℚ) (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2574_0_0v (by simp) n2574_0_0t1
private theorem n2574_0_0j2 : SpanFeatureComponent (atomOwner ⟨2574,by decide⟩) 124 (⟨439974791,707788800,by decide,by decide⟩ : ℚ) (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2574_0_0v (by simp) n2574_0_0t2
private theorem n2574_0_0j3 : SpanFeatureComponent (atomOwner ⟨2574,by decide⟩) 124 (⟨439974791,707788800,by decide,by decide⟩ : ℚ) (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2574_0_0v (by simp) n2574_0_0t3
private theorem n2574_0_0j5 : SpanFeatureComponent (atomOwner ⟨2574,by decide⟩) 124 (⟨439974791,707788800,by decide,by decide⟩ : ℚ) (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2574_0_0v (by simp) n2574_0_0t5
private theorem n2574_0_0j6 : SpanFeatureComponent (atomOwner ⟨2574,by decide⟩) 124 (⟨439974791,707788800,by decide,by decide⟩ : ℚ) (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2574_0_0v (fun _ => activeSpan124) n2574_0_0t6
private theorem n2574_0_0j7 : SpanFeatureComponent (atomOwner ⟨2574,by decide⟩) 124 (⟨439974791,707788800,by decide,by decide⟩ : ℚ) (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2574_0_0v (by simp) n2574_0_0t7
private theorem n2574_0_0j8 : SpanFeatureComponent (atomOwner ⟨2574,by decide⟩) 124 (⟨439974791,707788800,by decide,by decide⟩ : ℚ) (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2574_0_0v (by simp) n2574_0_0t8
private theorem n2574_0_0j9 : SpanFeatureComponent (atomOwner ⟨2574,by decide⟩) 124 (⟨439974791,707788800,by decide,by decide⟩ : ℚ) (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2574_0_0v (by simp) n2574_0_0t9
private theorem n2574_0_0j4 : SpanFeatureComponent (atomOwner ⟨2574,by decide⟩) 124 (⟨439974791,707788800,by decide,by decide⟩ : ℚ) (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2574_valid endpointValue2575_valid endpointPass2574_4
private theorem n2574_0_0j10 : SpanFeatureComponent (atomOwner ⟨2574,by decide⟩) 124 (⟨439974791,707788800,by decide,by decide⟩ : ℚ) (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2574_valid endpointValue2575_valid endpointPass2574_10
theorem atomReplay2574 : Numerics.SpanFeatureBounds (atomOwner ⟨2574,by decide⟩) (atomSpan ⟨2574,by decide⟩) (atomLeft ⟨2574,by decide⟩) (atomRight ⟨2574,by decide⟩) := by
  have hs : atomSpan ⟨2574,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2574,by decide⟩ = (⟨439974791,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2574,by decide⟩ = (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2574_0_0j0
  · exact n2574_0_0j1
  · exact n2574_0_0j2
  · exact n2574_0_0j3
  · exact n2574_0_0j4
  · exact n2574_0_0j5
  · exact n2574_0_0j6
  · exact n2574_0_0j7
  · exact n2574_0_0j8
  · exact n2574_0_0j9
  · exact n2574_0_0j10
private theorem n2575_0_0j0 : SpanFeatureComponent (atomOwner ⟨2575,by decide⟩) 124 (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) (⟨130366767,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2575_0_0v (by simp) n2575_0_0t0
private theorem n2575_0_0j1 : SpanFeatureComponent (atomOwner ⟨2575,by decide⟩) 124 (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) (⟨130366767,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2575_0_0v (by simp) n2575_0_0t1
private theorem n2575_0_0j2 : SpanFeatureComponent (atomOwner ⟨2575,by decide⟩) 124 (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) (⟨130366767,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2575_0_0v (by simp) n2575_0_0t2
private theorem n2575_0_0j3 : SpanFeatureComponent (atomOwner ⟨2575,by decide⟩) 124 (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) (⟨130366767,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2575_0_0v (by simp) n2575_0_0t3
private theorem n2575_0_0j5 : SpanFeatureComponent (atomOwner ⟨2575,by decide⟩) 124 (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) (⟨130366767,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2575_0_0v (by simp) n2575_0_0t5
private theorem n2575_0_0j6 : SpanFeatureComponent (atomOwner ⟨2575,by decide⟩) 124 (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) (⟨130366767,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2575_0_0v (fun _ => activeSpan124) n2575_0_0t6
private theorem n2575_0_0j7 : SpanFeatureComponent (atomOwner ⟨2575,by decide⟩) 124 (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) (⟨130366767,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2575_0_0v (by simp) n2575_0_0t7
private theorem n2575_0_0j8 : SpanFeatureComponent (atomOwner ⟨2575,by decide⟩) 124 (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) (⟨130366767,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2575_0_0v (by simp) n2575_0_0t8
private theorem n2575_0_0j9 : SpanFeatureComponent (atomOwner ⟨2575,by decide⟩) 124 (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) (⟨130366767,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2575_0_0v (by simp) n2575_0_0t9
private theorem n2575_0_0j4 : SpanFeatureComponent (atomOwner ⟨2575,by decide⟩) 124 (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) (⟨130366767,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2575_valid endpointValue2576_valid endpointPass2575_4
private theorem n2575_0_0j10 : SpanFeatureComponent (atomOwner ⟨2575,by decide⟩) 124 (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) (⟨130366767,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2575_valid endpointValue2576_valid endpointPass2575_10
theorem atomReplay2575 : Numerics.SpanFeatureBounds (atomOwner ⟨2575,by decide⟩) (atomSpan ⟨2575,by decide⟩) (atomLeft ⟨2575,by decide⟩) (atomRight ⟨2575,by decide⟩) := by
  have hs : atomSpan ⟨2575,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2575,by decide⟩ = (⟨1126352155,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2575,by decide⟩ = (⟨130366767,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2575_0_0j0
  · exact n2575_0_0j1
  · exact n2575_0_0j2
  · exact n2575_0_0j3
  · exact n2575_0_0j4
  · exact n2575_0_0j5
  · exact n2575_0_0j6
  · exact n2575_0_0j7
  · exact n2575_0_0j8
  · exact n2575_0_0j9
  · exact n2575_0_0j10
private theorem n2576_0_0j0 : SpanFeatureComponent (atomOwner ⟨2576,by decide⟩) 124 (⟨130366767,209715200,by decide,by decide⟩ : ℚ) (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2576_0_0v (by simp) n2576_0_0t0
private theorem n2576_0_0j1 : SpanFeatureComponent (atomOwner ⟨2576,by decide⟩) 124 (⟨130366767,209715200,by decide,by decide⟩ : ℚ) (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2576_0_0v (by simp) n2576_0_0t1
private theorem n2576_0_0j2 : SpanFeatureComponent (atomOwner ⟨2576,by decide⟩) 124 (⟨130366767,209715200,by decide,by decide⟩ : ℚ) (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2576_0_0v (by simp) n2576_0_0t2
private theorem n2576_0_0j3 : SpanFeatureComponent (atomOwner ⟨2576,by decide⟩) 124 (⟨130366767,209715200,by decide,by decide⟩ : ℚ) (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2576_0_0v (by simp) n2576_0_0t3
private theorem n2576_0_0j5 : SpanFeatureComponent (atomOwner ⟨2576,by decide⟩) 124 (⟨130366767,209715200,by decide,by decide⟩ : ℚ) (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2576_0_0v (by simp) n2576_0_0t5
private theorem n2576_0_0j6 : SpanFeatureComponent (atomOwner ⟨2576,by decide⟩) 124 (⟨130366767,209715200,by decide,by decide⟩ : ℚ) (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2576_0_0v (fun _ => activeSpan124) n2576_0_0t6
private theorem n2576_0_0j7 : SpanFeatureComponent (atomOwner ⟨2576,by decide⟩) 124 (⟨130366767,209715200,by decide,by decide⟩ : ℚ) (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2576_0_0v (by simp) n2576_0_0t7
private theorem n2576_0_0j8 : SpanFeatureComponent (atomOwner ⟨2576,by decide⟩) 124 (⟨130366767,209715200,by decide,by decide⟩ : ℚ) (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2576_0_0v (by simp) n2576_0_0t8
private theorem n2576_0_0j9 : SpanFeatureComponent (atomOwner ⟨2576,by decide⟩) 124 (⟨130366767,209715200,by decide,by decide⟩ : ℚ) (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2576_0_0v (by simp) n2576_0_0t9
private theorem n2576_0_0j4 : SpanFeatureComponent (atomOwner ⟨2576,by decide⟩) 124 (⟨130366767,209715200,by decide,by decide⟩ : ℚ) (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2576_valid endpointValue2577_valid endpointPass2576_4
private theorem n2576_0_0j10 : SpanFeatureComponent (atomOwner ⟨2576,by decide⟩) 124 (⟨130366767,209715200,by decide,by decide⟩ : ℚ) (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2576_valid endpointValue2577_valid endpointPass2576_10
theorem atomReplay2576 : Numerics.SpanFeatureBounds (atomOwner ⟨2576,by decide⟩) (atomSpan ⟨2576,by decide⟩) (atomLeft ⟨2576,by decide⟩) (atomRight ⟨2576,by decide⟩) := by
  have hs : atomSpan ⟨2576,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2576,by decide⟩ = (⟨130366767,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2576,by decide⟩ = (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2576_0_0j0
  · exact n2576_0_0j1
  · exact n2576_0_0j2
  · exact n2576_0_0j3
  · exact n2576_0_0j4
  · exact n2576_0_0j5
  · exact n2576_0_0j6
  · exact n2576_0_0j7
  · exact n2576_0_0j8
  · exact n2576_0_0j9
  · exact n2576_0_0j10
private theorem n2577_0_0j0 : SpanFeatureComponent (atomOwner ⟨2577,by decide⟩) 124 (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) (⟨11000023,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2577_0_0v (by simp) n2577_0_0t0
private theorem n2577_0_0j1 : SpanFeatureComponent (atomOwner ⟨2577,by decide⟩) 124 (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) (⟨11000023,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2577_0_0v (by simp) n2577_0_0t1
private theorem n2577_0_0j2 : SpanFeatureComponent (atomOwner ⟨2577,by decide⟩) 124 (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) (⟨11000023,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2577_0_0v (by simp) n2577_0_0t2
private theorem n2577_0_0j3 : SpanFeatureComponent (atomOwner ⟨2577,by decide⟩) 124 (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) (⟨11000023,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2577_0_0v (by simp) n2577_0_0t3
private theorem n2577_0_0j5 : SpanFeatureComponent (atomOwner ⟨2577,by decide⟩) 124 (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) (⟨11000023,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2577_0_0v (by simp) n2577_0_0t5
private theorem n2577_0_0j6 : SpanFeatureComponent (atomOwner ⟨2577,by decide⟩) 124 (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) (⟨11000023,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2577_0_0v (fun _ => activeSpan124) n2577_0_0t6
private theorem n2577_0_0j7 : SpanFeatureComponent (atomOwner ⟨2577,by decide⟩) 124 (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) (⟨11000023,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2577_0_0v (by simp) n2577_0_0t7
private theorem n2577_0_0j8 : SpanFeatureComponent (atomOwner ⟨2577,by decide⟩) 124 (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) (⟨11000023,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2577_0_0v (by simp) n2577_0_0t8
private theorem n2577_0_0j9 : SpanFeatureComponent (atomOwner ⟨2577,by decide⟩) 124 (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) (⟨11000023,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2577_0_0v (by simp) n2577_0_0t9
private theorem n2577_0_0j4 : SpanFeatureComponent (atomOwner ⟨2577,by decide⟩) 124 (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) (⟨11000023,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2577_valid endpointValue2578_valid endpointPass2577_4
private theorem n2577_0_0j10 : SpanFeatureComponent (atomOwner ⟨2577,by decide⟩) 124 (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) (⟨11000023,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2577_valid endpointValue2578_valid endpointPass2577_10
theorem atomReplay2577 : Numerics.SpanFeatureBounds (atomOwner ⟨2577,by decide⟩) (atomSpan ⟨2577,by decide⟩) (atomLeft ⟨2577,by decide⟩) (atomRight ⟨2577,by decide⟩) := by
  have hs : atomSpan ⟨2577,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2577,by decide⟩ = (⟨28159640009,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2577,by decide⟩ = (⟨11000023,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2577_0_0j0
  · exact n2577_0_0j1
  · exact n2577_0_0j2
  · exact n2577_0_0j3
  · exact n2577_0_0j4
  · exact n2577_0_0j5
  · exact n2577_0_0j6
  · exact n2577_0_0j7
  · exact n2577_0_0j8
  · exact n2577_0_0j9
  · exact n2577_0_0j10
private theorem n2578_0_0j0 : SpanFeatureComponent (atomOwner ⟨2578,by decide⟩) 124 (⟨11000023,17694720,by decide,by decide⟩ : ℚ) (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2578_0_0v (by simp) n2578_0_0t0
private theorem n2578_0_0j1 : SpanFeatureComponent (atomOwner ⟨2578,by decide⟩) 124 (⟨11000023,17694720,by decide,by decide⟩ : ℚ) (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2578_0_0v (by simp) n2578_0_0t1
private theorem n2578_0_0j2 : SpanFeatureComponent (atomOwner ⟨2578,by decide⟩) 124 (⟨11000023,17694720,by decide,by decide⟩ : ℚ) (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2578_0_0v (by simp) n2578_0_0t2
private theorem n2578_0_0j3 : SpanFeatureComponent (atomOwner ⟨2578,by decide⟩) 124 (⟨11000023,17694720,by decide,by decide⟩ : ℚ) (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2578_0_0v (by simp) n2578_0_0t3
private theorem n2578_0_0j5 : SpanFeatureComponent (atomOwner ⟨2578,by decide⟩) 124 (⟨11000023,17694720,by decide,by decide⟩ : ℚ) (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2578_0_0v (by simp) n2578_0_0t5
private theorem n2578_0_0j6 : SpanFeatureComponent (atomOwner ⟨2578,by decide⟩) 124 (⟨11000023,17694720,by decide,by decide⟩ : ℚ) (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2578_0_0v (fun _ => activeSpan124) n2578_0_0t6
private theorem n2578_0_0j7 : SpanFeatureComponent (atomOwner ⟨2578,by decide⟩) 124 (⟨11000023,17694720,by decide,by decide⟩ : ℚ) (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2578_0_0v (by simp) n2578_0_0t7
private theorem n2578_0_0j8 : SpanFeatureComponent (atomOwner ⟨2578,by decide⟩) 124 (⟨11000023,17694720,by decide,by decide⟩ : ℚ) (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2578_0_0v (by simp) n2578_0_0t8
private theorem n2578_0_0j9 : SpanFeatureComponent (atomOwner ⟨2578,by decide⟩) 124 (⟨11000023,17694720,by decide,by decide⟩ : ℚ) (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2578_0_0v (by simp) n2578_0_0t9
private theorem n2578_0_0j4 : SpanFeatureComponent (atomOwner ⟨2578,by decide⟩) 124 (⟨11000023,17694720,by decide,by decide⟩ : ℚ) (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2578_valid endpointValue2579_valid endpointPass2578_4
private theorem n2578_0_0j10 : SpanFeatureComponent (atomOwner ⟨2578,by decide⟩) 124 (⟨11000023,17694720,by decide,by decide⟩ : ℚ) (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2578_valid endpointValue2579_valid endpointPass2578_10
theorem atomReplay2578 : Numerics.SpanFeatureBounds (atomOwner ⟨2578,by decide⟩) (atomSpan ⟨2578,by decide⟩) (atomLeft ⟨2578,by decide⟩) (atomRight ⟨2578,by decide⟩) := by
  have hs : atomSpan ⟨2578,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2578,by decide⟩ = (⟨11000023,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2578,by decide⟩ = (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2578_0_0j0
  · exact n2578_0_0j1
  · exact n2578_0_0j2
  · exact n2578_0_0j3
  · exact n2578_0_0j4
  · exact n2578_0_0j5
  · exact n2578_0_0j6
  · exact n2578_0_0j7
  · exact n2578_0_0j8
  · exact n2578_0_0j9
  · exact n2578_0_0j10
private theorem n2579_0_0j0 : SpanFeatureComponent (atomOwner ⟨2579,by decide⟩) 124 (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) (⟨140804491,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2579_0_0v (by simp) n2579_0_0t0
private theorem n2579_0_0j1 : SpanFeatureComponent (atomOwner ⟨2579,by decide⟩) 124 (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) (⟨140804491,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2579_0_0v (by simp) n2579_0_0t1
private theorem n2579_0_0j2 : SpanFeatureComponent (atomOwner ⟨2579,by decide⟩) 124 (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) (⟨140804491,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2579_0_0v (by simp) n2579_0_0t2
private theorem n2579_0_0j3 : SpanFeatureComponent (atomOwner ⟨2579,by decide⟩) 124 (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) (⟨140804491,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2579_0_0v (by simp) n2579_0_0t3
private theorem n2579_0_0j5 : SpanFeatureComponent (atomOwner ⟨2579,by decide⟩) 124 (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) (⟨140804491,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2579_0_0v (by simp) n2579_0_0t5
private theorem n2579_0_0j6 : SpanFeatureComponent (atomOwner ⟨2579,by decide⟩) 124 (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) (⟨140804491,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2579_0_0v (fun _ => activeSpan124) n2579_0_0t6
private theorem n2579_0_0j7 : SpanFeatureComponent (atomOwner ⟨2579,by decide⟩) 124 (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) (⟨140804491,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2579_0_0v (by simp) n2579_0_0t7
private theorem n2579_0_0j8 : SpanFeatureComponent (atomOwner ⟨2579,by decide⟩) 124 (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) (⟨140804491,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2579_0_0v (by simp) n2579_0_0t8
private theorem n2579_0_0j9 : SpanFeatureComponent (atomOwner ⟨2579,by decide⟩) 124 (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) (⟨140804491,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2579_0_0v (by simp) n2579_0_0t9
private theorem n2579_0_0j4 : SpanFeatureComponent (atomOwner ⟨2579,by decide⟩) 124 (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) (⟨140804491,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2579_valid endpointValue2580_valid endpointPass2579_4
private theorem n2579_0_0j10 : SpanFeatureComponent (atomOwner ⟨2579,by decide⟩) 124 (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) (⟨140804491,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2579_valid endpointValue2580_valid endpointPass2579_10
theorem atomReplay2579 : Numerics.SpanFeatureBounds (atomOwner ⟨2579,by decide⟩) (atomSpan ⟨2579,by decide⟩) (atomLeft ⟨2579,by decide⟩) (atomRight ⟨2579,by decide⟩) := by
  have hs : atomSpan ⟨2579,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2579,by decide⟩ = (⟨1042980677,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2579,by decide⟩ = (⟨140804491,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2579_0_0j0
  · exact n2579_0_0j1
  · exact n2579_0_0j2
  · exact n2579_0_0j3
  · exact n2579_0_0j4
  · exact n2579_0_0j5
  · exact n2579_0_0j6
  · exact n2579_0_0j7
  · exact n2579_0_0j8
  · exact n2579_0_0j9
  · exact n2579_0_0j10
private theorem n2580_0_0j0 : SpanFeatureComponent (atomOwner ⟨2580,by decide⟩) 124 (⟨140804491,226492416,by decide,by decide⟩ : ℚ) (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2580_0_0v (by simp) n2580_0_0t0
private theorem n2580_0_0j1 : SpanFeatureComponent (atomOwner ⟨2580,by decide⟩) 124 (⟨140804491,226492416,by decide,by decide⟩ : ℚ) (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2580_0_0v (by simp) n2580_0_0t1
private theorem n2580_0_0j2 : SpanFeatureComponent (atomOwner ⟨2580,by decide⟩) 124 (⟨140804491,226492416,by decide,by decide⟩ : ℚ) (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2580_0_0v (by simp) n2580_0_0t2
private theorem n2580_0_0j3 : SpanFeatureComponent (atomOwner ⟨2580,by decide⟩) 124 (⟨140804491,226492416,by decide,by decide⟩ : ℚ) (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2580_0_0v (by simp) n2580_0_0t3
private theorem n2580_0_0j5 : SpanFeatureComponent (atomOwner ⟨2580,by decide⟩) 124 (⟨140804491,226492416,by decide,by decide⟩ : ℚ) (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2580_0_0v (by simp) n2580_0_0t5
private theorem n2580_0_0j6 : SpanFeatureComponent (atomOwner ⟨2580,by decide⟩) 124 (⟨140804491,226492416,by decide,by decide⟩ : ℚ) (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2580_0_0v (fun _ => activeSpan124) n2580_0_0t6
private theorem n2580_0_0j7 : SpanFeatureComponent (atomOwner ⟨2580,by decide⟩) 124 (⟨140804491,226492416,by decide,by decide⟩ : ℚ) (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2580_0_0v (by simp) n2580_0_0t7
private theorem n2580_0_0j8 : SpanFeatureComponent (atomOwner ⟨2580,by decide⟩) 124 (⟨140804491,226492416,by decide,by decide⟩ : ℚ) (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2580_0_0v (by simp) n2580_0_0t8
private theorem n2580_0_0j9 : SpanFeatureComponent (atomOwner ⟨2580,by decide⟩) 124 (⟨140804491,226492416,by decide,by decide⟩ : ℚ) (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2580_0_0v (by simp) n2580_0_0t9
private theorem n2580_0_0j4 : SpanFeatureComponent (atomOwner ⟨2580,by decide⟩) 124 (⟨140804491,226492416,by decide,by decide⟩ : ℚ) (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2580_valid endpointValue2581_valid endpointPass2580_4
private theorem n2580_0_0j10 : SpanFeatureComponent (atomOwner ⟨2580,by decide⟩) 124 (⟨140804491,226492416,by decide,by decide⟩ : ℚ) (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2580_valid endpointValue2581_valid endpointPass2580_10
theorem atomReplay2580 : Numerics.SpanFeatureBounds (atomOwner ⟨2580,by decide⟩) (atomSpan ⟨2580,by decide⟩) (atomLeft ⟨2580,by decide⟩) (atomRight ⟨2580,by decide⟩) := by
  have hs : atomSpan ⟨2580,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2580,by decide⟩ = (⟨140804491,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2580,by decide⟩ = (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2580_0_0j0
  · exact n2580_0_0j1
  · exact n2580_0_0j2
  · exact n2580_0_0j3
  · exact n2580_0_0j4
  · exact n2580_0_0j5
  · exact n2580_0_0j6
  · exact n2580_0_0j7
  · exact n2580_0_0j8
  · exact n2580_0_0j9
  · exact n2580_0_0j10
private theorem n2581_0_0j0 : SpanFeatureComponent (atomOwner ⟨2581,by decide⟩) 124 (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) (⟨16297303,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2581_0_0v (by simp) n2581_0_0t0
private theorem n2581_0_0j1 : SpanFeatureComponent (atomOwner ⟨2581,by decide⟩) 124 (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) (⟨16297303,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2581_0_0v (by simp) n2581_0_0t1
private theorem n2581_0_0j2 : SpanFeatureComponent (atomOwner ⟨2581,by decide⟩) 124 (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) (⟨16297303,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2581_0_0v (by simp) n2581_0_0t2
private theorem n2581_0_0j3 : SpanFeatureComponent (atomOwner ⟨2581,by decide⟩) 124 (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) (⟨16297303,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2581_0_0v (by simp) n2581_0_0t3
private theorem n2581_0_0j5 : SpanFeatureComponent (atomOwner ⟨2581,by decide⟩) 124 (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) (⟨16297303,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2581_0_0v (by simp) n2581_0_0t5
private theorem n2581_0_0j6 : SpanFeatureComponent (atomOwner ⟨2581,by decide⟩) 124 (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) (⟨16297303,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2581_0_0v (fun _ => activeSpan124) n2581_0_0t6
private theorem n2581_0_0j7 : SpanFeatureComponent (atomOwner ⟨2581,by decide⟩) 124 (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) (⟨16297303,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2581_0_0v (by simp) n2581_0_0t7
private theorem n2581_0_0j8 : SpanFeatureComponent (atomOwner ⟨2581,by decide⟩) 124 (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) (⟨16297303,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2581_0_0v (by simp) n2581_0_0t8
private theorem n2581_0_0j9 : SpanFeatureComponent (atomOwner ⟨2581,by decide⟩) 124 (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) (⟨16297303,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2581_0_0v (by simp) n2581_0_0t9
private theorem n2581_0_0j4 : SpanFeatureComponent (atomOwner ⟨2581,by decide⟩) 124 (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) (⟨16297303,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2581_valid endpointValue2582_valid endpointPass2581_4
private theorem n2581_0_0j10 : SpanFeatureComponent (atomOwner ⟨2581,by decide⟩) 124 (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) (⟨16297303,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2581_valid endpointValue2582_valid endpointPass2581_10
theorem atomReplay2581 : Numerics.SpanFeatureBounds (atomOwner ⟨2581,by decide⟩) (atomSpan ⟨2581,by decide⟩) (atomLeft ⟨2581,by decide⟩) (atomRight ⟨2581,by decide⟩) := by
  have hs : atomSpan ⟨2581,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2581,by decide⟩ = (⟨28161318637,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2581,by decide⟩ = (⟨16297303,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2581_0_0j0
  · exact n2581_0_0j1
  · exact n2581_0_0j2
  · exact n2581_0_0j3
  · exact n2581_0_0j4
  · exact n2581_0_0j5
  · exact n2581_0_0j6
  · exact n2581_0_0j7
  · exact n2581_0_0j8
  · exact n2581_0_0j9
  · exact n2581_0_0j10
private theorem n2582_0_0j0 : SpanFeatureComponent (atomOwner ⟨2582,by decide⟩) 124 (⟨16297303,26214400,by decide,by decide⟩ : ℚ) (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2582_0_0v (by simp) n2582_0_0t0
private theorem n2582_0_0j1 : SpanFeatureComponent (atomOwner ⟨2582,by decide⟩) 124 (⟨16297303,26214400,by decide,by decide⟩ : ℚ) (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2582_0_0v (by simp) n2582_0_0t1
private theorem n2582_0_0j2 : SpanFeatureComponent (atomOwner ⟨2582,by decide⟩) 124 (⟨16297303,26214400,by decide,by decide⟩ : ℚ) (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2582_0_0v (by simp) n2582_0_0t2
private theorem n2582_0_0j3 : SpanFeatureComponent (atomOwner ⟨2582,by decide⟩) 124 (⟨16297303,26214400,by decide,by decide⟩ : ℚ) (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2582_0_0v (by simp) n2582_0_0t3
private theorem n2582_0_0j5 : SpanFeatureComponent (atomOwner ⟨2582,by decide⟩) 124 (⟨16297303,26214400,by decide,by decide⟩ : ℚ) (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2582_0_0v (by simp) n2582_0_0t5
private theorem n2582_0_0j6 : SpanFeatureComponent (atomOwner ⟨2582,by decide⟩) 124 (⟨16297303,26214400,by decide,by decide⟩ : ℚ) (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2582_0_0v (fun _ => activeSpan124) n2582_0_0t6
private theorem n2582_0_0j7 : SpanFeatureComponent (atomOwner ⟨2582,by decide⟩) 124 (⟨16297303,26214400,by decide,by decide⟩ : ℚ) (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2582_0_0v (by simp) n2582_0_0t7
private theorem n2582_0_0j8 : SpanFeatureComponent (atomOwner ⟨2582,by decide⟩) 124 (⟨16297303,26214400,by decide,by decide⟩ : ℚ) (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2582_0_0v (by simp) n2582_0_0t8
private theorem n2582_0_0j9 : SpanFeatureComponent (atomOwner ⟨2582,by decide⟩) 124 (⟨16297303,26214400,by decide,by decide⟩ : ℚ) (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2582_0_0v (by simp) n2582_0_0t9
private theorem n2582_0_0j4 : SpanFeatureComponent (atomOwner ⟨2582,by decide⟩) 124 (⟨16297303,26214400,by decide,by decide⟩ : ℚ) (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2582_valid endpointValue2583_valid endpointPass2582_4
private theorem n2582_0_0j10 : SpanFeatureComponent (atomOwner ⟨2582,by decide⟩) 124 (⟨16297303,26214400,by decide,by decide⟩ : ℚ) (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2582_valid endpointValue2583_valid endpointPass2582_10
theorem atomReplay2582 : Numerics.SpanFeatureBounds (atomOwner ⟨2582,by decide⟩) (atomSpan ⟨2582,by decide⟩) (atomLeft ⟨2582,by decide⟩) (atomRight ⟨2582,by decide⟩) := by
  have hs : atomSpan ⟨2582,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2582,by decide⟩ = (⟨16297303,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2582,by decide⟩ = (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2582_0_0j0
  · exact n2582_0_0j1
  · exact n2582_0_0j2
  · exact n2582_0_0j3
  · exact n2582_0_0j4
  · exact n2582_0_0j5
  · exact n2582_0_0j6
  · exact n2582_0_0j7
  · exact n2582_0_0j8
  · exact n2582_0_0j9
  · exact n2582_0_0j10
private theorem n2583_0_0j0 : SpanFeatureComponent (atomOwner ⟨2583,by decide⟩) 124 (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2583_0_0v (by simp) n2583_0_0t0
private theorem n2583_0_0j1 : SpanFeatureComponent (atomOwner ⟨2583,by decide⟩) 124 (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2583_0_0v (by simp) n2583_0_0t1
private theorem n2583_0_0j2 : SpanFeatureComponent (atomOwner ⟨2583,by decide⟩) 124 (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2583_0_0v (by simp) n2583_0_0t2
private theorem n2583_0_0j3 : SpanFeatureComponent (atomOwner ⟨2583,by decide⟩) 124 (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2583_0_0v (by simp) n2583_0_0t3
private theorem n2583_0_0j5 : SpanFeatureComponent (atomOwner ⟨2583,by decide⟩) 124 (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2583_0_0v (by simp) n2583_0_0t5
private theorem n2583_0_0j6 : SpanFeatureComponent (atomOwner ⟨2583,by decide⟩) 124 (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2583_0_0v (fun _ => activeSpan124) n2583_0_0t6
private theorem n2583_0_0j7 : SpanFeatureComponent (atomOwner ⟨2583,by decide⟩) 124 (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2583_0_0v (by simp) n2583_0_0t7
private theorem n2583_0_0j8 : SpanFeatureComponent (atomOwner ⟨2583,by decide⟩) 124 (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2583_0_0v (by simp) n2583_0_0t8
private theorem n2583_0_0j9 : SpanFeatureComponent (atomOwner ⟨2583,by decide⟩) 124 (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2583_0_0v (by simp) n2583_0_0t9
private theorem n2583_0_0j4 : SpanFeatureComponent (atomOwner ⟨2583,by decide⟩) 124 (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2583_valid endpointValue2584_valid endpointPass2583_4
private theorem n2583_0_0j10 : SpanFeatureComponent (atomOwner ⟨2583,by decide⟩) 124 (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2583_valid endpointValue2584_valid endpointPass2583_10
theorem atomReplay2583 : Numerics.SpanFeatureBounds (atomOwner ⟨2583,by decide⟩) (atomSpan ⟨2583,by decide⟩) (atomLeft ⟨2583,by decide⟩) (atomRight ⟨2583,by decide⟩) := by
  have hs : atomSpan ⟨2583,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2583,by decide⟩ = (⟨5632432207,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2583,by decide⟩ = (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2583_0_0j0
  · exact n2583_0_0j1
  · exact n2583_0_0j2
  · exact n2583_0_0j3
  · exact n2583_0_0j4
  · exact n2583_0_0j5
  · exact n2583_0_0j6
  · exact n2583_0_0j7
  · exact n2583_0_0j8
  · exact n2583_0_0j9
  · exact n2583_0_0j10
private theorem n2584_0_0j0 : SpanFeatureComponent (atomOwner ⟨2584,by decide⟩) 124 (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) (⟨41722971,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2584_0_0v (by simp) n2584_0_0t0
private theorem n2584_0_0j1 : SpanFeatureComponent (atomOwner ⟨2584,by decide⟩) 124 (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) (⟨41722971,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2584_0_0v (by simp) n2584_0_0t1
private theorem n2584_0_0j2 : SpanFeatureComponent (atomOwner ⟨2584,by decide⟩) 124 (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) (⟨41722971,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2584_0_0v (by simp) n2584_0_0t2
private theorem n2584_0_0j3 : SpanFeatureComponent (atomOwner ⟨2584,by decide⟩) 124 (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) (⟨41722971,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2584_0_0v (by simp) n2584_0_0t3
private theorem n2584_0_0j5 : SpanFeatureComponent (atomOwner ⟨2584,by decide⟩) 124 (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) (⟨41722971,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2584_0_0v (by simp) n2584_0_0t5
private theorem n2584_0_0j6 : SpanFeatureComponent (atomOwner ⟨2584,by decide⟩) 124 (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) (⟨41722971,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2584_0_0v (fun _ => activeSpan124) n2584_0_0t6
private theorem n2584_0_0j7 : SpanFeatureComponent (atomOwner ⟨2584,by decide⟩) 124 (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) (⟨41722971,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2584_0_0v (by simp) n2584_0_0t7
private theorem n2584_0_0j8 : SpanFeatureComponent (atomOwner ⟨2584,by decide⟩) 124 (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) (⟨41722971,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2584_0_0v (by simp) n2584_0_0t8
private theorem n2584_0_0j9 : SpanFeatureComponent (atomOwner ⟨2584,by decide⟩) 124 (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) (⟨41722971,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2584_0_0v (by simp) n2584_0_0t9
private theorem n2584_0_0j4 : SpanFeatureComponent (atomOwner ⟨2584,by decide⟩) 124 (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) (⟨41722971,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2584_valid endpointValue2585_valid endpointPass2584_4
private theorem n2584_0_0j10 : SpanFeatureComponent (atomOwner ⟨2584,by decide⟩) 124 (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) (⟨41722971,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2584_valid endpointValue2585_valid endpointPass2584_10
theorem atomReplay2584 : Numerics.SpanFeatureBounds (atomOwner ⟨2584,by decide⟩) (atomSpan ⟨2584,by decide⟩) (atomLeft ⟨2584,by decide⟩) (atomRight ⟨2584,by decide⟩) := by
  have hs : atomSpan ⟨2584,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2584,by decide⟩ = (⟨3520322873,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2584,by decide⟩ = (⟨41722971,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2584_0_0j0
  · exact n2584_0_0j1
  · exact n2584_0_0j2
  · exact n2584_0_0j3
  · exact n2584_0_0j4
  · exact n2584_0_0j5
  · exact n2584_0_0j6
  · exact n2584_0_0j7
  · exact n2584_0_0j8
  · exact n2584_0_0j9
  · exact n2584_0_0j10
private theorem n2585_0_0j0 : SpanFeatureComponent (atomOwner ⟨2585,by decide⟩) 124 (⟨41722971,67108864,by decide,by decide⟩ : ℚ) (⟨6875837,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2585_0_0v (by simp) n2585_0_0t0
private theorem n2585_0_0j1 : SpanFeatureComponent (atomOwner ⟨2585,by decide⟩) 124 (⟨41722971,67108864,by decide,by decide⟩ : ℚ) (⟨6875837,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2585_0_0v (by simp) n2585_0_0t1
private theorem n2585_0_0j2 : SpanFeatureComponent (atomOwner ⟨2585,by decide⟩) 124 (⟨41722971,67108864,by decide,by decide⟩ : ℚ) (⟨6875837,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2585_0_0v (by simp) n2585_0_0t2
private theorem n2585_0_0j3 : SpanFeatureComponent (atomOwner ⟨2585,by decide⟩) 124 (⟨41722971,67108864,by decide,by decide⟩ : ℚ) (⟨6875837,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2585_0_0v (by simp) n2585_0_0t3
private theorem n2585_0_0j5 : SpanFeatureComponent (atomOwner ⟨2585,by decide⟩) 124 (⟨41722971,67108864,by decide,by decide⟩ : ℚ) (⟨6875837,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2585_0_0v (by simp) n2585_0_0t5
private theorem n2585_0_0j6 : SpanFeatureComponent (atomOwner ⟨2585,by decide⟩) 124 (⟨41722971,67108864,by decide,by decide⟩ : ℚ) (⟨6875837,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2585_0_0v (fun _ => activeSpan124) n2585_0_0t6
private theorem n2585_0_0j7 : SpanFeatureComponent (atomOwner ⟨2585,by decide⟩) 124 (⟨41722971,67108864,by decide,by decide⟩ : ℚ) (⟨6875837,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2585_0_0v (by simp) n2585_0_0t7
private theorem n2585_0_0j8 : SpanFeatureComponent (atomOwner ⟨2585,by decide⟩) 124 (⟨41722971,67108864,by decide,by decide⟩ : ℚ) (⟨6875837,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2585_0_0v (by simp) n2585_0_0t8
private theorem n2585_0_0j9 : SpanFeatureComponent (atomOwner ⟨2585,by decide⟩) 124 (⟨41722971,67108864,by decide,by decide⟩ : ℚ) (⟨6875837,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2585_0_0v (by simp) n2585_0_0t9
private theorem n2585_0_0j4 : SpanFeatureComponent (atomOwner ⟨2585,by decide⟩) 124 (⟨41722971,67108864,by decide,by decide⟩ : ℚ) (⟨6875837,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2585_valid endpointValue2586_valid endpointPass2585_4
private theorem n2585_0_0j10 : SpanFeatureComponent (atomOwner ⟨2585,by decide⟩) 124 (⟨41722971,67108864,by decide,by decide⟩ : ℚ) (⟨6875837,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2585_valid endpointValue2586_valid endpointPass2585_10
theorem atomReplay2585 : Numerics.SpanFeatureBounds (atomOwner ⟨2585,by decide⟩) (atomSpan ⟨2585,by decide⟩) (atomLeft ⟨2585,by decide⟩) (atomRight ⟨2585,by decide⟩) := by
  have hs : atomSpan ⟨2585,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2585,by decide⟩ = (⟨41722971,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2585,by decide⟩ = (⟨6875837,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2585_0_0j0
  · exact n2585_0_0j1
  · exact n2585_0_0j2
  · exact n2585_0_0j3
  · exact n2585_0_0j4
  · exact n2585_0_0j5
  · exact n2585_0_0j6
  · exact n2585_0_0j7
  · exact n2585_0_0j8
  · exact n2585_0_0j9
  · exact n2585_0_0j10
private theorem n2586_0_0j0 : SpanFeatureComponent (atomOwner ⟨2586,by decide⟩) 124 (⟨6875837,11059200,by decide,by decide⟩ : ℚ) (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2586_0_0v (by simp) n2586_0_0t0
private theorem n2586_0_0j1 : SpanFeatureComponent (atomOwner ⟨2586,by decide⟩) 124 (⟨6875837,11059200,by decide,by decide⟩ : ℚ) (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2586_0_0v (by simp) n2586_0_0t1
private theorem n2586_0_0j2 : SpanFeatureComponent (atomOwner ⟨2586,by decide⟩) 124 (⟨6875837,11059200,by decide,by decide⟩ : ℚ) (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2586_0_0v (by simp) n2586_0_0t2
private theorem n2586_0_0j3 : SpanFeatureComponent (atomOwner ⟨2586,by decide⟩) 124 (⟨6875837,11059200,by decide,by decide⟩ : ℚ) (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2586_0_0v (by simp) n2586_0_0t3
private theorem n2586_0_0j5 : SpanFeatureComponent (atomOwner ⟨2586,by decide⟩) 124 (⟨6875837,11059200,by decide,by decide⟩ : ℚ) (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2586_0_0v (by simp) n2586_0_0t5
private theorem n2586_0_0j6 : SpanFeatureComponent (atomOwner ⟨2586,by decide⟩) 124 (⟨6875837,11059200,by decide,by decide⟩ : ℚ) (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2586_0_0v (fun _ => activeSpan124) n2586_0_0t6
private theorem n2586_0_0j7 : SpanFeatureComponent (atomOwner ⟨2586,by decide⟩) 124 (⟨6875837,11059200,by decide,by decide⟩ : ℚ) (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2586_0_0v (by simp) n2586_0_0t7
private theorem n2586_0_0j8 : SpanFeatureComponent (atomOwner ⟨2586,by decide⟩) 124 (⟨6875837,11059200,by decide,by decide⟩ : ℚ) (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2586_0_0v (by simp) n2586_0_0t8
private theorem n2586_0_0j9 : SpanFeatureComponent (atomOwner ⟨2586,by decide⟩) 124 (⟨6875837,11059200,by decide,by decide⟩ : ℚ) (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2586_0_0v (by simp) n2586_0_0t9
private theorem n2586_0_0j4 : SpanFeatureComponent (atomOwner ⟨2586,by decide⟩) 124 (⟨6875837,11059200,by decide,by decide⟩ : ℚ) (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2586_valid endpointValue2587_valid endpointPass2586_4
private theorem n2586_0_0j10 : SpanFeatureComponent (atomOwner ⟨2586,by decide⟩) 124 (⟨6875837,11059200,by decide,by decide⟩ : ℚ) (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2586_valid endpointValue2587_valid endpointPass2586_10
theorem atomReplay2586 : Numerics.SpanFeatureBounds (atomOwner ⟨2586,by decide⟩) (atomSpan ⟨2586,by decide⟩) (atomLeft ⟨2586,by decide⟩) (atomRight ⟨2586,by decide⟩) := by
  have hs : atomSpan ⟨2586,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2586,by decide⟩ = (⟨6875837,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2586,by decide⟩ = (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2586_0_0j0
  · exact n2586_0_0j1
  · exact n2586_0_0j2
  · exact n2586_0_0j3
  · exact n2586_0_0j4
  · exact n2586_0_0j5
  · exact n2586_0_0j6
  · exact n2586_0_0j7
  · exact n2586_0_0j8
  · exact n2586_0_0j9
  · exact n2586_0_0j10
private theorem n2587_0_0j0 : SpanFeatureComponent (atomOwner ⟨2587,by decide⟩) 124 (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) (⟨26078033,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2587_0_0v (by simp) n2587_0_0t0
private theorem n2587_0_0j1 : SpanFeatureComponent (atomOwner ⟨2587,by decide⟩) 124 (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) (⟨26078033,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2587_0_0v (by simp) n2587_0_0t1
private theorem n2587_0_0j2 : SpanFeatureComponent (atomOwner ⟨2587,by decide⟩) 124 (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) (⟨26078033,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2587_0_0v (by simp) n2587_0_0t2
private theorem n2587_0_0j3 : SpanFeatureComponent (atomOwner ⟨2587,by decide⟩) 124 (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) (⟨26078033,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2587_0_0v (by simp) n2587_0_0t3
private theorem n2587_0_0j5 : SpanFeatureComponent (atomOwner ⟨2587,by decide⟩) 124 (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) (⟨26078033,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2587_0_0v (by simp) n2587_0_0t5
private theorem n2587_0_0j6 : SpanFeatureComponent (atomOwner ⟨2587,by decide⟩) 124 (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) (⟨26078033,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2587_0_0v (fun _ => activeSpan124) n2587_0_0t6
private theorem n2587_0_0j7 : SpanFeatureComponent (atomOwner ⟨2587,by decide⟩) 124 (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) (⟨26078033,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2587_0_0v (by simp) n2587_0_0t7
private theorem n2587_0_0j8 : SpanFeatureComponent (atomOwner ⟨2587,by decide⟩) 124 (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) (⟨26078033,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2587_0_0v (by simp) n2587_0_0t8
private theorem n2587_0_0j9 : SpanFeatureComponent (atomOwner ⟨2587,by decide⟩) 124 (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) (⟨26078033,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2587_0_0v (by simp) n2587_0_0t9
private theorem n2587_0_0j4 : SpanFeatureComponent (atomOwner ⟨2587,by decide⟩) 124 (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) (⟨26078033,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2587_valid endpointValue2588_valid endpointPass2587_4
private theorem n2587_0_0j10 : SpanFeatureComponent (atomOwner ⟨2587,by decide⟩) 124 (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) (⟨26078033,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2587_valid endpointValue2588_valid endpointPass2587_10
theorem atomReplay2587 : Numerics.SpanFeatureBounds (atomOwner ⟨2587,by decide⟩) (atomSpan ⟨2587,by decide⟩) (atomLeft ⟨2587,by decide⟩) (atomRight ⟨2587,by decide⟩) := by
  have hs : atomSpan ⟨2587,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2587,by decide⟩ = (⟨28163851759,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2587,by decide⟩ = (⟨26078033,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2587_0_0j0
  · exact n2587_0_0j1
  · exact n2587_0_0j2
  · exact n2587_0_0j3
  · exact n2587_0_0j4
  · exact n2587_0_0j5
  · exact n2587_0_0j6
  · exact n2587_0_0j7
  · exact n2587_0_0j8
  · exact n2587_0_0j9
  · exact n2587_0_0j10
private theorem n2588_0_0j0 : SpanFeatureComponent (atomOwner ⟨2588,by decide⟩) 124 (⟨26078033,41943040,by decide,by decide⟩ : ℚ) (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2588_0_0v (by simp) n2588_0_0t0
private theorem n2588_0_0j1 : SpanFeatureComponent (atomOwner ⟨2588,by decide⟩) 124 (⟨26078033,41943040,by decide,by decide⟩ : ℚ) (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2588_0_0v (by simp) n2588_0_0t1
private theorem n2588_0_0j2 : SpanFeatureComponent (atomOwner ⟨2588,by decide⟩) 124 (⟨26078033,41943040,by decide,by decide⟩ : ℚ) (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2588_0_0v (by simp) n2588_0_0t2
private theorem n2588_0_0j3 : SpanFeatureComponent (atomOwner ⟨2588,by decide⟩) 124 (⟨26078033,41943040,by decide,by decide⟩ : ℚ) (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2588_0_0v (by simp) n2588_0_0t3
private theorem n2588_0_0j5 : SpanFeatureComponent (atomOwner ⟨2588,by decide⟩) 124 (⟨26078033,41943040,by decide,by decide⟩ : ℚ) (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2588_0_0v (by simp) n2588_0_0t5
private theorem n2588_0_0j6 : SpanFeatureComponent (atomOwner ⟨2588,by decide⟩) 124 (⟨26078033,41943040,by decide,by decide⟩ : ℚ) (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2588_0_0v (fun _ => activeSpan124) n2588_0_0t6
private theorem n2588_0_0j7 : SpanFeatureComponent (atomOwner ⟨2588,by decide⟩) 124 (⟨26078033,41943040,by decide,by decide⟩ : ℚ) (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2588_0_0v (by simp) n2588_0_0t7
private theorem n2588_0_0j8 : SpanFeatureComponent (atomOwner ⟨2588,by decide⟩) 124 (⟨26078033,41943040,by decide,by decide⟩ : ℚ) (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2588_0_0v (by simp) n2588_0_0t8
private theorem n2588_0_0j9 : SpanFeatureComponent (atomOwner ⟨2588,by decide⟩) 124 (⟨26078033,41943040,by decide,by decide⟩ : ℚ) (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2588_0_0v (by simp) n2588_0_0t9
private theorem n2588_0_0j4 : SpanFeatureComponent (atomOwner ⟨2588,by decide⟩) 124 (⟨26078033,41943040,by decide,by decide⟩ : ℚ) (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2588_valid endpointValue2589_valid endpointPass2588_4
private theorem n2588_0_0j10 : SpanFeatureComponent (atomOwner ⟨2588,by decide⟩) 124 (⟨26078033,41943040,by decide,by decide⟩ : ℚ) (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2588_valid endpointValue2589_valid endpointPass2588_10
theorem atomReplay2588 : Numerics.SpanFeatureBounds (atomOwner ⟨2588,by decide⟩) (atomSpan ⟨2588,by decide⟩) (atomLeft ⟨2588,by decide⟩) (atomRight ⟨2588,by decide⟩) := by
  have hs : atomSpan ⟨2588,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2588,by decide⟩ = (⟨26078033,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2588,by decide⟩ = (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2588_0_0j0
  · exact n2588_0_0j1
  · exact n2588_0_0j2
  · exact n2588_0_0j3
  · exact n2588_0_0j4
  · exact n2588_0_0j5
  · exact n2588_0_0j6
  · exact n2588_0_0j7
  · exact n2588_0_0j8
  · exact n2588_0_0j9
  · exact n2588_0_0j10
private theorem n2589_0_0j0 : SpanFeatureComponent (atomOwner ⟨2589,by decide⟩) 124 (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) (⟨17603203,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2589_0_0v (by simp) n2589_0_0t0
private theorem n2589_0_0j1 : SpanFeatureComponent (atomOwner ⟨2589,by decide⟩) 124 (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) (⟨17603203,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2589_0_0v (by simp) n2589_0_0t1
private theorem n2589_0_0j2 : SpanFeatureComponent (atomOwner ⟨2589,by decide⟩) 124 (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) (⟨17603203,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2589_0_0v (by simp) n2589_0_0t2
private theorem n2589_0_0j3 : SpanFeatureComponent (atomOwner ⟨2589,by decide⟩) 124 (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) (⟨17603203,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2589_0_0v (by simp) n2589_0_0t3
private theorem n2589_0_0j5 : SpanFeatureComponent (atomOwner ⟨2589,by decide⟩) 124 (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) (⟨17603203,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2589_0_0v (by simp) n2589_0_0t5
private theorem n2589_0_0j6 : SpanFeatureComponent (atomOwner ⟨2589,by decide⟩) 124 (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) (⟨17603203,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2589_0_0v (fun _ => activeSpan124) n2589_0_0t6
private theorem n2589_0_0j7 : SpanFeatureComponent (atomOwner ⟨2589,by decide⟩) 124 (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) (⟨17603203,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2589_0_0v (by simp) n2589_0_0t7
private theorem n2589_0_0j8 : SpanFeatureComponent (atomOwner ⟨2589,by decide⟩) 124 (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) (⟨17603203,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2589_0_0v (by simp) n2589_0_0t8
private theorem n2589_0_0j9 : SpanFeatureComponent (atomOwner ⟨2589,by decide⟩) 124 (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) (⟨17603203,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2589_0_0v (by simp) n2589_0_0t9
private theorem n2589_0_0j4 : SpanFeatureComponent (atomOwner ⟨2589,by decide⟩) 124 (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) (⟨17603203,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2589_valid endpointValue2590_valid endpointPass2589_4
private theorem n2589_0_0j10 : SpanFeatureComponent (atomOwner ⟨2589,by decide⟩) 124 (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) (⟨17603203,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2589_valid endpointValue2590_valid endpointPass2589_10
theorem atomReplay2589 : Numerics.SpanFeatureBounds (atomOwner ⟨2589,by decide⟩) (atomSpan ⟨2589,by decide⟩) (atomLeft ⟨2589,by decide⟩) (atomRight ⟨2589,by decide⟩) := by
  have hs : atomSpan ⟨2589,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2589,by decide⟩ = (⟨28164699989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2589,by decide⟩ = (⟨17603203,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2589_0_0j0
  · exact n2589_0_0j1
  · exact n2589_0_0j2
  · exact n2589_0_0j3
  · exact n2589_0_0j4
  · exact n2589_0_0j5
  · exact n2589_0_0j6
  · exact n2589_0_0j7
  · exact n2589_0_0j8
  · exact n2589_0_0j9
  · exact n2589_0_0j10
private theorem n2590_0_0j0 : SpanFeatureComponent (atomOwner ⟨2590,by decide⟩) 124 (⟨17603203,28311552,by decide,by decide⟩ : ℚ) (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2590_0_0v (by simp) n2590_0_0t0
private theorem n2590_0_0j1 : SpanFeatureComponent (atomOwner ⟨2590,by decide⟩) 124 (⟨17603203,28311552,by decide,by decide⟩ : ℚ) (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2590_0_0v (by simp) n2590_0_0t1
private theorem n2590_0_0j2 : SpanFeatureComponent (atomOwner ⟨2590,by decide⟩) 124 (⟨17603203,28311552,by decide,by decide⟩ : ℚ) (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2590_0_0v (by simp) n2590_0_0t2
private theorem n2590_0_0j3 : SpanFeatureComponent (atomOwner ⟨2590,by decide⟩) 124 (⟨17603203,28311552,by decide,by decide⟩ : ℚ) (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2590_0_0v (by simp) n2590_0_0t3
private theorem n2590_0_0j5 : SpanFeatureComponent (atomOwner ⟨2590,by decide⟩) 124 (⟨17603203,28311552,by decide,by decide⟩ : ℚ) (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2590_0_0v (by simp) n2590_0_0t5
private theorem n2590_0_0j6 : SpanFeatureComponent (atomOwner ⟨2590,by decide⟩) 124 (⟨17603203,28311552,by decide,by decide⟩ : ℚ) (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2590_0_0v (fun _ => activeSpan124) n2590_0_0t6
private theorem n2590_0_0j7 : SpanFeatureComponent (atomOwner ⟨2590,by decide⟩) 124 (⟨17603203,28311552,by decide,by decide⟩ : ℚ) (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2590_0_0v (by simp) n2590_0_0t7
private theorem n2590_0_0j8 : SpanFeatureComponent (atomOwner ⟨2590,by decide⟩) 124 (⟨17603203,28311552,by decide,by decide⟩ : ℚ) (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2590_0_0v (by simp) n2590_0_0t8
private theorem n2590_0_0j9 : SpanFeatureComponent (atomOwner ⟨2590,by decide⟩) 124 (⟨17603203,28311552,by decide,by decide⟩ : ℚ) (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2590_0_0v (by simp) n2590_0_0t9
private theorem n2590_0_0j4 : SpanFeatureComponent (atomOwner ⟨2590,by decide⟩) 124 (⟨17603203,28311552,by decide,by decide⟩ : ℚ) (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2590_valid endpointValue2591_valid endpointPass2590_4
private theorem n2590_0_0j10 : SpanFeatureComponent (atomOwner ⟨2590,by decide⟩) 124 (⟨17603203,28311552,by decide,by decide⟩ : ℚ) (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2590_valid endpointValue2591_valid endpointPass2590_10
theorem atomReplay2590 : Numerics.SpanFeatureBounds (atomOwner ⟨2590,by decide⟩) (atomSpan ⟨2590,by decide⟩) (atomLeft ⟨2590,by decide⟩) (atomRight ⟨2590,by decide⟩) := by
  have hs : atomSpan ⟨2590,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2590,by decide⟩ = (⟨17603203,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2590,by decide⟩ = (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2590_0_0j0
  · exact n2590_0_0j1
  · exact n2590_0_0j2
  · exact n2590_0_0j3
  · exact n2590_0_0j4
  · exact n2590_0_0j5
  · exact n2590_0_0j6
  · exact n2590_0_0j7
  · exact n2590_0_0j8
  · exact n2590_0_0j9
  · exact n2590_0_0j10
private theorem n2591_0_0j0 : SpanFeatureComponent (atomOwner ⟨2591,by decide⟩) 124 (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2591_0_0v (by simp) n2591_0_0t0
private theorem n2591_0_0j1 : SpanFeatureComponent (atomOwner ⟨2591,by decide⟩) 124 (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2591_0_0v (by simp) n2591_0_0t1
private theorem n2591_0_0j2 : SpanFeatureComponent (atomOwner ⟨2591,by decide⟩) 124 (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2591_0_0v (by simp) n2591_0_0t2
private theorem n2591_0_0j3 : SpanFeatureComponent (atomOwner ⟨2591,by decide⟩) 124 (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2591_0_0v (by simp) n2591_0_0t3
private theorem n2591_0_0j5 : SpanFeatureComponent (atomOwner ⟨2591,by decide⟩) 124 (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2591_0_0v (by simp) n2591_0_0t5
private theorem n2591_0_0j6 : SpanFeatureComponent (atomOwner ⟨2591,by decide⟩) 124 (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2591_0_0v (fun _ => activeSpan124) n2591_0_0t6
private theorem n2591_0_0j7 : SpanFeatureComponent (atomOwner ⟨2591,by decide⟩) 124 (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2591_0_0v (by simp) n2591_0_0t7
private theorem n2591_0_0j8 : SpanFeatureComponent (atomOwner ⟨2591,by decide⟩) 124 (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2591_0_0v (by simp) n2591_0_0t8
private theorem n2591_0_0j9 : SpanFeatureComponent (atomOwner ⟨2591,by decide⟩) 124 (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2591_0_0v (by simp) n2591_0_0t9
private theorem n2591_0_0j4 : SpanFeatureComponent (atomOwner ⟨2591,by decide⟩) 124 (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2591_valid endpointValue2592_valid endpointPass2591_4
private theorem n2591_0_0j10 : SpanFeatureComponent (atomOwner ⟨2591,by decide⟩) 124 (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2591_valid endpointValue2592_valid endpointPass2591_10
theorem atomReplay2591 : Numerics.SpanFeatureBounds (atomOwner ⟨2591,by decide⟩) (atomSpan ⟨2591,by decide⟩) (atomLeft ⟨2591,by decide⟩) (atomRight ⟨2591,by decide⟩) := by
  have hs : atomSpan ⟨2591,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2591,by decide⟩ = (⟨1043168521,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2591,by decide⟩ = (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2591_0_0j0
  · exact n2591_0_0j1
  · exact n2591_0_0j2
  · exact n2591_0_0j3
  · exact n2591_0_0j4
  · exact n2591_0_0j5
  · exact n2591_0_0j6
  · exact n2591_0_0j7
  · exact n2591_0_0j8
  · exact n2591_0_0j9
  · exact n2591_0_0j10

theorem replayPart80 : CoversIndices AtomReplayed 2560 2592 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2560 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2560
  · intro h
    exact atomReplay2561
  · intro h
    exact atomReplay2562
  · intro h
    exact atomReplay2563
  · intro h
    exact atomReplay2564
  · intro h
    exact atomReplay2565
  · intro h
    exact atomReplay2566
  · intro h
    exact atomReplay2567
  · intro h
    exact atomReplay2568
  · intro h
    exact atomReplay2569
  · intro h
    exact atomReplay2570
  · intro h
    exact atomReplay2571
  · intro h
    exact atomReplay2572
  · intro h
    exact atomReplay2573
  · intro h
    exact atomReplay2574
  · intro h
    exact atomReplay2575
  · intro h
    exact atomReplay2576
  · intro h
    exact atomReplay2577
  · intro h
    exact atomReplay2578
  · intro h
    exact atomReplay2579
  · intro h
    exact atomReplay2580
  · intro h
    exact atomReplay2581
  · intro h
    exact atomReplay2582
  · intro h
    exact atomReplay2583
  · intro h
    exact atomReplay2584
  · intro h
    exact atomReplay2585
  · intro h
    exact atomReplay2586
  · intro h
    exact atomReplay2587
  · intro h
    exact atomReplay2588
  · intro h
    exact atomReplay2589
  · intro h
    exact atomReplay2590
  · intro h
    exact atomReplay2591
end Frankl.CertificateFeature
