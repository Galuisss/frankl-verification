import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part220
import Frankl.CertificateFeatureReplay.Part218
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7040_0_0j0 : SpanFeatureComponent (atomOwner ⟨7040,by decide⟩) 131 (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) (⟨137802071,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7040_0_0v (by simp) n7040_0_0t0
private theorem n7040_0_0j1 : SpanFeatureComponent (atomOwner ⟨7040,by decide⟩) 131 (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) (⟨137802071,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7040_0_0v (by simp) n7040_0_0t1
private theorem n7040_0_0j2 : SpanFeatureComponent (atomOwner ⟨7040,by decide⟩) 131 (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) (⟨137802071,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7040_0_0v (by simp) n7040_0_0t2
private theorem n7040_0_0j3 : SpanFeatureComponent (atomOwner ⟨7040,by decide⟩) 131 (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) (⟨137802071,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7040_0_0v (by simp) n7040_0_0t3
private theorem n7040_0_0j5 : SpanFeatureComponent (atomOwner ⟨7040,by decide⟩) 131 (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) (⟨137802071,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7040_0_0v (by simp) n7040_0_0t5
private theorem n7040_0_0j6 : SpanFeatureComponent (atomOwner ⟨7040,by decide⟩) 131 (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) (⟨137802071,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7040_0_0v (fun _ => activeSpan131) n7040_0_0t6
private theorem n7040_0_0j7 : SpanFeatureComponent (atomOwner ⟨7040,by decide⟩) 131 (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) (⟨137802071,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7040_0_0v (by simp) n7040_0_0t7
private theorem n7040_0_0j8 : SpanFeatureComponent (atomOwner ⟨7040,by decide⟩) 131 (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) (⟨137802071,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7040_0_0v (by simp) n7040_0_0t8
private theorem n7040_0_0j9 : SpanFeatureComponent (atomOwner ⟨7040,by decide⟩) 131 (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) (⟨137802071,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7040_0_0v (by simp) n7040_0_0t9
private theorem n7040_0_0j4 : SpanFeatureComponent (atomOwner ⟨7040,by decide⟩) 131 (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) (⟨137802071,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7040_valid endpointValue7041_valid endpointPass7040_4
private theorem n7040_0_0j10 : SpanFeatureComponent (atomOwner ⟨7040,by decide⟩) 131 (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) (⟨137802071,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7040_valid endpointValue7041_valid endpointPass7040_10
theorem atomReplay7040 : Numerics.SpanFeatureBounds (atomOwner ⟨7040,by decide⟩) (atomSpan ⟨7040,by decide⟩) (atomLeft ⟨7040,by decide⟩) (atomRight ⟨7040,by decide⟩) := by
  have hs : atomSpan ⟨7040,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7040,by decide⟩ = (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7040,by decide⟩ = (⟨137802071,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7040_0_0j0
  · exact n7040_0_0j1
  · exact n7040_0_0j2
  · exact n7040_0_0j3
  · exact n7040_0_0j4
  · exact n7040_0_0j5
  · exact n7040_0_0j6
  · exact n7040_0_0j7
  · exact n7040_0_0j8
  · exact n7040_0_0j9
  · exact n7040_0_0j10
private theorem n7041_0_0j0 : SpanFeatureComponent (atomOwner ⟨7041,by decide⟩) 131 (⟨137802071,209715200,by decide,by decide⟩ : ℚ) (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7041_0_0v (by simp) n7041_0_0t0
private theorem n7041_0_0j1 : SpanFeatureComponent (atomOwner ⟨7041,by decide⟩) 131 (⟨137802071,209715200,by decide,by decide⟩ : ℚ) (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7041_0_0v (by simp) n7041_0_0t1
private theorem n7041_0_0j2 : SpanFeatureComponent (atomOwner ⟨7041,by decide⟩) 131 (⟨137802071,209715200,by decide,by decide⟩ : ℚ) (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7041_0_0v (by simp) n7041_0_0t2
private theorem n7041_0_0j3 : SpanFeatureComponent (atomOwner ⟨7041,by decide⟩) 131 (⟨137802071,209715200,by decide,by decide⟩ : ℚ) (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7041_0_0v (by simp) n7041_0_0t3
private theorem n7041_0_0j5 : SpanFeatureComponent (atomOwner ⟨7041,by decide⟩) 131 (⟨137802071,209715200,by decide,by decide⟩ : ℚ) (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7041_0_0v (by simp) n7041_0_0t5
private theorem n7041_0_0j6 : SpanFeatureComponent (atomOwner ⟨7041,by decide⟩) 131 (⟨137802071,209715200,by decide,by decide⟩ : ℚ) (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7041_0_0v (fun _ => activeSpan131) n7041_0_0t6
private theorem n7041_0_0j7 : SpanFeatureComponent (atomOwner ⟨7041,by decide⟩) 131 (⟨137802071,209715200,by decide,by decide⟩ : ℚ) (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7041_0_0v (by simp) n7041_0_0t7
private theorem n7041_0_0j8 : SpanFeatureComponent (atomOwner ⟨7041,by decide⟩) 131 (⟨137802071,209715200,by decide,by decide⟩ : ℚ) (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7041_0_0v (by simp) n7041_0_0t8
private theorem n7041_0_0j9 : SpanFeatureComponent (atomOwner ⟨7041,by decide⟩) 131 (⟨137802071,209715200,by decide,by decide⟩ : ℚ) (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7041_0_0v (by simp) n7041_0_0t9
private theorem n7041_0_0j4 : SpanFeatureComponent (atomOwner ⟨7041,by decide⟩) 131 (⟨137802071,209715200,by decide,by decide⟩ : ℚ) (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7041_valid endpointValue7042_valid endpointPass7041_4
private theorem n7041_0_0j10 : SpanFeatureComponent (atomOwner ⟨7041,by decide⟩) 131 (⟨137802071,209715200,by decide,by decide⟩ : ℚ) (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7041_valid endpointValue7042_valid endpointPass7041_10
theorem atomReplay7041 : Numerics.SpanFeatureBounds (atomOwner ⟨7041,by decide⟩) (atomSpan ⟨7041,by decide⟩) (atomLeft ⟨7041,by decide⟩) (atomRight ⟨7041,by decide⟩) := by
  have hs : atomSpan ⟨7041,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7041,by decide⟩ = (⟨137802071,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7041,by decide⟩ = (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7041_0_0j0
  · exact n7041_0_0j1
  · exact n7041_0_0j2
  · exact n7041_0_0j3
  · exact n7041_0_0j4
  · exact n7041_0_0j5
  · exact n7041_0_0j6
  · exact n7041_0_0j7
  · exact n7041_0_0j8
  · exact n7041_0_0j9
  · exact n7041_0_0j10
private theorem n7042_0_0j0 : SpanFeatureComponent (atomOwner ⟨7042,by decide⟩) 131 (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) (⟨58136957,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7042_0_0v (by simp) n7042_0_0t0
private theorem n7042_0_0j1 : SpanFeatureComponent (atomOwner ⟨7042,by decide⟩) 131 (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) (⟨58136957,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7042_0_0v (by simp) n7042_0_0t1
private theorem n7042_0_0j2 : SpanFeatureComponent (atomOwner ⟨7042,by decide⟩) 131 (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) (⟨58136957,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7042_0_0v (by simp) n7042_0_0t2
private theorem n7042_0_0j3 : SpanFeatureComponent (atomOwner ⟨7042,by decide⟩) 131 (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) (⟨58136957,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7042_0_0v (by simp) n7042_0_0t3
private theorem n7042_0_0j5 : SpanFeatureComponent (atomOwner ⟨7042,by decide⟩) 131 (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) (⟨58136957,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7042_0_0v (by simp) n7042_0_0t5
private theorem n7042_0_0j6 : SpanFeatureComponent (atomOwner ⟨7042,by decide⟩) 131 (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) (⟨58136957,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7042_0_0v (fun _ => activeSpan131) n7042_0_0t6
private theorem n7042_0_0j7 : SpanFeatureComponent (atomOwner ⟨7042,by decide⟩) 131 (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) (⟨58136957,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7042_0_0v (by simp) n7042_0_0t7
private theorem n7042_0_0j8 : SpanFeatureComponent (atomOwner ⟨7042,by decide⟩) 131 (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) (⟨58136957,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7042_0_0v (by simp) n7042_0_0t8
private theorem n7042_0_0j9 : SpanFeatureComponent (atomOwner ⟨7042,by decide⟩) 131 (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) (⟨58136957,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7042_0_0v (by simp) n7042_0_0t9
private theorem n7042_0_0j4 : SpanFeatureComponent (atomOwner ⟨7042,by decide⟩) 131 (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) (⟨58136957,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7042_valid endpointValue7043_valid endpointPass7042_4
private theorem n7042_0_0j10 : SpanFeatureComponent (atomOwner ⟨7042,by decide⟩) 131 (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) (⟨58136957,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7042_valid endpointValue7043_valid endpointPass7042_10
theorem atomReplay7042 : Numerics.SpanFeatureBounds (atomOwner ⟨7042,by decide⟩) (atomSpan ⟨7042,by decide⟩) (atomLeft ⟨7042,by decide⟩) (atomRight ⟨7042,by decide⟩) := by
  have hs : atomSpan ⟨7042,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7042,by decide⟩ = (⟨29765684537,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7042,by decide⟩ = (⟨58136957,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7042_0_0j0
  · exact n7042_0_0j1
  · exact n7042_0_0j2
  · exact n7042_0_0j3
  · exact n7042_0_0j4
  · exact n7042_0_0j5
  · exact n7042_0_0j6
  · exact n7042_0_0j7
  · exact n7042_0_0j8
  · exact n7042_0_0j9
  · exact n7042_0_0j10
private theorem n7043_0_0j0 : SpanFeatureComponent (atomOwner ⟨7043,by decide⟩) 131 (⟨58136957,88473600,by decide,by decide⟩ : ℚ) (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7043_0_0v (by simp) n7043_0_0t0
private theorem n7043_0_0j1 : SpanFeatureComponent (atomOwner ⟨7043,by decide⟩) 131 (⟨58136957,88473600,by decide,by decide⟩ : ℚ) (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7043_0_0v (by simp) n7043_0_0t1
private theorem n7043_0_0j2 : SpanFeatureComponent (atomOwner ⟨7043,by decide⟩) 131 (⟨58136957,88473600,by decide,by decide⟩ : ℚ) (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7043_0_0v (by simp) n7043_0_0t2
private theorem n7043_0_0j3 : SpanFeatureComponent (atomOwner ⟨7043,by decide⟩) 131 (⟨58136957,88473600,by decide,by decide⟩ : ℚ) (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7043_0_0v (by simp) n7043_0_0t3
private theorem n7043_0_0j5 : SpanFeatureComponent (atomOwner ⟨7043,by decide⟩) 131 (⟨58136957,88473600,by decide,by decide⟩ : ℚ) (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7043_0_0v (by simp) n7043_0_0t5
private theorem n7043_0_0j6 : SpanFeatureComponent (atomOwner ⟨7043,by decide⟩) 131 (⟨58136957,88473600,by decide,by decide⟩ : ℚ) (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7043_0_0v (fun _ => activeSpan131) n7043_0_0t6
private theorem n7043_0_0j7 : SpanFeatureComponent (atomOwner ⟨7043,by decide⟩) 131 (⟨58136957,88473600,by decide,by decide⟩ : ℚ) (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7043_0_0v (by simp) n7043_0_0t7
private theorem n7043_0_0j8 : SpanFeatureComponent (atomOwner ⟨7043,by decide⟩) 131 (⟨58136957,88473600,by decide,by decide⟩ : ℚ) (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7043_0_0v (by simp) n7043_0_0t8
private theorem n7043_0_0j9 : SpanFeatureComponent (atomOwner ⟨7043,by decide⟩) 131 (⟨58136957,88473600,by decide,by decide⟩ : ℚ) (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7043_0_0v (by simp) n7043_0_0t9
private theorem n7043_0_0j4 : SpanFeatureComponent (atomOwner ⟨7043,by decide⟩) 131 (⟨58136957,88473600,by decide,by decide⟩ : ℚ) (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7043_valid endpointValue7044_valid endpointPass7043_4
private theorem n7043_0_0j10 : SpanFeatureComponent (atomOwner ⟨7043,by decide⟩) 131 (⟨58136957,88473600,by decide,by decide⟩ : ℚ) (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7043_valid endpointValue7044_valid endpointPass7043_10
theorem atomReplay7043 : Numerics.SpanFeatureBounds (atomOwner ⟨7043,by decide⟩) (atomSpan ⟨7043,by decide⟩) (atomLeft ⟨7043,by decide⟩) (atomRight ⟨7043,by decide⟩) := by
  have hs : atomSpan ⟨7043,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7043,by decide⟩ = (⟨58136957,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7043,by decide⟩ = (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7043_0_0j0
  · exact n7043_0_0j1
  · exact n7043_0_0j2
  · exact n7043_0_0j3
  · exact n7043_0_0j4
  · exact n7043_0_0j5
  · exact n7043_0_0j6
  · exact n7043_0_0j7
  · exact n7043_0_0j8
  · exact n7043_0_0j9
  · exact n7043_0_0j10
private theorem n7044_0_0j0 : SpanFeatureComponent (atomOwner ⟨7044,by decide⟩) 131 (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7044_0_0v (by simp) n7044_0_0t0
private theorem n7044_0_0j1 : SpanFeatureComponent (atomOwner ⟨7044,by decide⟩) 131 (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7044_0_0v (by simp) n7044_0_0t1
private theorem n7044_0_0j2 : SpanFeatureComponent (atomOwner ⟨7044,by decide⟩) 131 (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7044_0_0v (by simp) n7044_0_0t2
private theorem n7044_0_0j3 : SpanFeatureComponent (atomOwner ⟨7044,by decide⟩) 131 (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7044_0_0v (by simp) n7044_0_0t3
private theorem n7044_0_0j5 : SpanFeatureComponent (atomOwner ⟨7044,by decide⟩) 131 (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7044_0_0v (by simp) n7044_0_0t5
private theorem n7044_0_0j6 : SpanFeatureComponent (atomOwner ⟨7044,by decide⟩) 131 (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7044_0_0v (fun _ => activeSpan131) n7044_0_0t6
private theorem n7044_0_0j7 : SpanFeatureComponent (atomOwner ⟨7044,by decide⟩) 131 (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7044_0_0v (by simp) n7044_0_0t7
private theorem n7044_0_0j8 : SpanFeatureComponent (atomOwner ⟨7044,by decide⟩) 131 (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7044_0_0v (by simp) n7044_0_0t8
private theorem n7044_0_0j9 : SpanFeatureComponent (atomOwner ⟨7044,by decide⟩) 131 (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7044_0_0v (by simp) n7044_0_0t9
private theorem n7044_0_0j4 : SpanFeatureComponent (atomOwner ⟨7044,by decide⟩) 131 (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7044_valid endpointValue7045_valid endpointPass7044_4
private theorem n7044_0_0j10 : SpanFeatureComponent (atomOwner ⟨7044,by decide⟩) 131 (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7044_valid endpointValue7045_valid endpointPass7044_10
theorem atomReplay7044 : Numerics.SpanFeatureBounds (atomOwner ⟨7044,by decide⟩) (atomSpan ⟨7044,by decide⟩) (atomLeft ⟨7044,by decide⟩) (atomRight ⟨7044,by decide⟩) := by
  have hs : atomSpan ⟨7044,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7044,by decide⟩ = (⟨1102465173,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7044,by decide⟩ = (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7044_0_0j0
  · exact n7044_0_0j1
  · exact n7044_0_0j2
  · exact n7044_0_0j3
  · exact n7044_0_0j4
  · exact n7044_0_0j5
  · exact n7044_0_0j6
  · exact n7044_0_0j7
  · exact n7044_0_0j8
  · exact n7044_0_0j9
  · exact n7044_0_0j10
private theorem n7045_0_0j0 : SpanFeatureComponent (atomOwner ⟨7045,by decide⟩) 131 (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7045_0_0v (by simp) n7045_0_0t0
private theorem n7045_0_0j1 : SpanFeatureComponent (atomOwner ⟨7045,by decide⟩) 131 (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7045_0_0v (by simp) n7045_0_0t1
private theorem n7045_0_0j2 : SpanFeatureComponent (atomOwner ⟨7045,by decide⟩) 131 (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7045_0_0v (by simp) n7045_0_0t2
private theorem n7045_0_0j3 : SpanFeatureComponent (atomOwner ⟨7045,by decide⟩) 131 (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7045_0_0v (by simp) n7045_0_0t3
private theorem n7045_0_0j5 : SpanFeatureComponent (atomOwner ⟨7045,by decide⟩) 131 (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7045_0_0v (by simp) n7045_0_0t5
private theorem n7045_0_0j6 : SpanFeatureComponent (atomOwner ⟨7045,by decide⟩) 131 (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7045_0_0v (fun _ => activeSpan131) n7045_0_0t6
private theorem n7045_0_0j7 : SpanFeatureComponent (atomOwner ⟨7045,by decide⟩) 131 (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7045_0_0v (by simp) n7045_0_0t7
private theorem n7045_0_0j8 : SpanFeatureComponent (atomOwner ⟨7045,by decide⟩) 131 (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7045_0_0v (by simp) n7045_0_0t8
private theorem n7045_0_0j9 : SpanFeatureComponent (atomOwner ⟨7045,by decide⟩) 131 (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7045_0_0v (by simp) n7045_0_0t9
private theorem n7045_0_0j4 : SpanFeatureComponent (atomOwner ⟨7045,by decide⟩) 131 (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7045_valid endpointValue7046_valid endpointPass7045_4
private theorem n7045_0_0j10 : SpanFeatureComponent (atomOwner ⟨7045,by decide⟩) 131 (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7045_valid endpointValue7046_valid endpointPass7045_10
theorem atomReplay7045 : Numerics.SpanFeatureBounds (atomOwner ⟨7045,by decide⟩) (atomSpan ⟨7045,by decide⟩) (atomLeft ⟨7045,by decide⟩) (atomRight ⟨7045,by decide⟩) := by
  have hs : atomSpan ⟨7045,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7045,by decide⟩ = (⟨3720874699,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7045,by decide⟩ = (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7045_0_0j0
  · exact n7045_0_0j1
  · exact n7045_0_0j2
  · exact n7045_0_0j3
  · exact n7045_0_0j4
  · exact n7045_0_0j5
  · exact n7045_0_0j6
  · exact n7045_0_0j7
  · exact n7045_0_0j8
  · exact n7045_0_0j9
  · exact n7045_0_0j10
private theorem n7046_0_0j0 : SpanFeatureComponent (atomOwner ⟨7046,by decide⟩) 131 (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) (⟨17226779,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7046_0_0v (by simp) n7046_0_0t0
private theorem n7046_0_0j1 : SpanFeatureComponent (atomOwner ⟨7046,by decide⟩) 131 (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) (⟨17226779,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7046_0_0v (by simp) n7046_0_0t1
private theorem n7046_0_0j2 : SpanFeatureComponent (atomOwner ⟨7046,by decide⟩) 131 (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) (⟨17226779,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7046_0_0v (by simp) n7046_0_0t2
private theorem n7046_0_0j3 : SpanFeatureComponent (atomOwner ⟨7046,by decide⟩) 131 (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) (⟨17226779,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7046_0_0v (by simp) n7046_0_0t3
private theorem n7046_0_0j5 : SpanFeatureComponent (atomOwner ⟨7046,by decide⟩) 131 (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) (⟨17226779,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7046_0_0v (by simp) n7046_0_0t5
private theorem n7046_0_0j6 : SpanFeatureComponent (atomOwner ⟨7046,by decide⟩) 131 (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) (⟨17226779,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7046_0_0v (fun _ => activeSpan131) n7046_0_0t6
private theorem n7046_0_0j7 : SpanFeatureComponent (atomOwner ⟨7046,by decide⟩) 131 (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) (⟨17226779,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7046_0_0v (by simp) n7046_0_0t7
private theorem n7046_0_0j8 : SpanFeatureComponent (atomOwner ⟨7046,by decide⟩) 131 (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) (⟨17226779,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7046_0_0v (by simp) n7046_0_0t8
private theorem n7046_0_0j9 : SpanFeatureComponent (atomOwner ⟨7046,by decide⟩) 131 (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) (⟨17226779,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7046_0_0v (by simp) n7046_0_0t9
private theorem n7046_0_0j4 : SpanFeatureComponent (atomOwner ⟨7046,by decide⟩) 131 (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) (⟨17226779,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7046_valid endpointValue7047_valid endpointPass7046_4
private theorem n7046_0_0j10 : SpanFeatureComponent (atomOwner ⟨7046,by decide⟩) 131 (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) (⟨17226779,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7046_valid endpointValue7047_valid endpointPass7046_10
theorem atomReplay7046 : Numerics.SpanFeatureBounds (atomOwner ⟨7046,by decide⟩) (atomSpan ⟨7046,by decide⟩) (atomLeft ⟨7046,by decide⟩) (atomRight ⟨7046,by decide⟩) := by
  have hs : atomSpan ⟨7046,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7046,by decide⟩ = (⟨29767435741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7046,by decide⟩ = (⟨17226779,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7046_0_0j0
  · exact n7046_0_0j1
  · exact n7046_0_0j2
  · exact n7046_0_0j3
  · exact n7046_0_0j4
  · exact n7046_0_0j5
  · exact n7046_0_0j6
  · exact n7046_0_0j7
  · exact n7046_0_0j8
  · exact n7046_0_0j9
  · exact n7046_0_0j10
private theorem n7047_0_0j0 : SpanFeatureComponent (atomOwner ⟨7047,by decide⟩) 131 (⟨17226779,26214400,by decide,by decide⟩ : ℚ) (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7047_0_0v (by simp) n7047_0_0t0
private theorem n7047_0_0j1 : SpanFeatureComponent (atomOwner ⟨7047,by decide⟩) 131 (⟨17226779,26214400,by decide,by decide⟩ : ℚ) (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7047_0_0v (by simp) n7047_0_0t1
private theorem n7047_0_0j2 : SpanFeatureComponent (atomOwner ⟨7047,by decide⟩) 131 (⟨17226779,26214400,by decide,by decide⟩ : ℚ) (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7047_0_0v (by simp) n7047_0_0t2
private theorem n7047_0_0j3 : SpanFeatureComponent (atomOwner ⟨7047,by decide⟩) 131 (⟨17226779,26214400,by decide,by decide⟩ : ℚ) (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7047_0_0v (by simp) n7047_0_0t3
private theorem n7047_0_0j5 : SpanFeatureComponent (atomOwner ⟨7047,by decide⟩) 131 (⟨17226779,26214400,by decide,by decide⟩ : ℚ) (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7047_0_0v (by simp) n7047_0_0t5
private theorem n7047_0_0j6 : SpanFeatureComponent (atomOwner ⟨7047,by decide⟩) 131 (⟨17226779,26214400,by decide,by decide⟩ : ℚ) (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7047_0_0v (fun _ => activeSpan131) n7047_0_0t6
private theorem n7047_0_0j7 : SpanFeatureComponent (atomOwner ⟨7047,by decide⟩) 131 (⟨17226779,26214400,by decide,by decide⟩ : ℚ) (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7047_0_0v (by simp) n7047_0_0t7
private theorem n7047_0_0j8 : SpanFeatureComponent (atomOwner ⟨7047,by decide⟩) 131 (⟨17226779,26214400,by decide,by decide⟩ : ℚ) (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7047_0_0v (by simp) n7047_0_0t8
private theorem n7047_0_0j9 : SpanFeatureComponent (atomOwner ⟨7047,by decide⟩) 131 (⟨17226779,26214400,by decide,by decide⟩ : ℚ) (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7047_0_0v (by simp) n7047_0_0t9
private theorem n7047_0_0j4 : SpanFeatureComponent (atomOwner ⟨7047,by decide⟩) 131 (⟨17226779,26214400,by decide,by decide⟩ : ℚ) (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7047_valid endpointValue7048_valid endpointPass7047_4
private theorem n7047_0_0j10 : SpanFeatureComponent (atomOwner ⟨7047,by decide⟩) 131 (⟨17226779,26214400,by decide,by decide⟩ : ℚ) (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7047_valid endpointValue7048_valid endpointPass7047_10
theorem atomReplay7047 : Numerics.SpanFeatureBounds (atomOwner ⟨7047,by decide⟩) (atomSpan ⟨7047,by decide⟩) (atomLeft ⟨7047,by decide⟩) (atomRight ⟨7047,by decide⟩) := by
  have hs : atomSpan ⟨7047,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7047,by decide⟩ = (⟨17226779,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7047,by decide⟩ = (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7047_0_0j0
  · exact n7047_0_0j1
  · exact n7047_0_0j2
  · exact n7047_0_0j3
  · exact n7047_0_0j4
  · exact n7047_0_0j5
  · exact n7047_0_0j6
  · exact n7047_0_0j7
  · exact n7047_0_0j8
  · exact n7047_0_0j9
  · exact n7047_0_0j10
private theorem n7048_0_0j0 : SpanFeatureComponent (atomOwner ⟨7048,by decide⟩) 131 (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7048_0_0v (by simp) n7048_0_0t0
private theorem n7048_0_0j1 : SpanFeatureComponent (atomOwner ⟨7048,by decide⟩) 131 (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7048_0_0v (by simp) n7048_0_0t1
private theorem n7048_0_0j2 : SpanFeatureComponent (atomOwner ⟨7048,by decide⟩) 131 (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7048_0_0v (by simp) n7048_0_0t2
private theorem n7048_0_0j3 : SpanFeatureComponent (atomOwner ⟨7048,by decide⟩) 131 (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7048_0_0v (by simp) n7048_0_0t3
private theorem n7048_0_0j5 : SpanFeatureComponent (atomOwner ⟨7048,by decide⟩) 131 (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7048_0_0v (by simp) n7048_0_0t5
private theorem n7048_0_0j6 : SpanFeatureComponent (atomOwner ⟨7048,by decide⟩) 131 (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7048_0_0v (fun _ => activeSpan131) n7048_0_0t6
private theorem n7048_0_0j7 : SpanFeatureComponent (atomOwner ⟨7048,by decide⟩) 131 (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7048_0_0v (by simp) n7048_0_0t7
private theorem n7048_0_0j8 : SpanFeatureComponent (atomOwner ⟨7048,by decide⟩) 131 (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7048_0_0v (by simp) n7048_0_0t8
private theorem n7048_0_0j9 : SpanFeatureComponent (atomOwner ⟨7048,by decide⟩) 131 (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7048_0_0v (by simp) n7048_0_0t9
private theorem n7048_0_0j4 : SpanFeatureComponent (atomOwner ⟨7048,by decide⟩) 131 (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7048_valid endpointValue7049_valid endpointPass7048_4
private theorem n7048_0_0j10 : SpanFeatureComponent (atomOwner ⟨7048,by decide⟩) 131 (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7048_valid endpointValue7049_valid endpointPass7048_10
theorem atomReplay7048 : Numerics.SpanFeatureBounds (atomOwner ⟨7048,by decide⟩) (atomSpan ⟨7048,by decide⟩) (atomLeft ⟨7048,by decide⟩) (atomRight ⟨7048,by decide⟩) := by
  have hs : atomSpan ⟨7048,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7048,by decide⟩ = (⟨29768312699,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7048,by decide⟩ = (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7048_0_0j0
  · exact n7048_0_0j1
  · exact n7048_0_0j2
  · exact n7048_0_0j3
  · exact n7048_0_0j4
  · exact n7048_0_0j5
  · exact n7048_0_0j6
  · exact n7048_0_0j7
  · exact n7048_0_0j8
  · exact n7048_0_0j9
  · exact n7048_0_0j10
private theorem n7049_0_0j0 : SpanFeatureComponent (atomOwner ⟨7049,by decide⟩) 131 (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7049_0_0v (by simp) n7049_0_0t0
private theorem n7049_0_0j1 : SpanFeatureComponent (atomOwner ⟨7049,by decide⟩) 131 (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7049_0_0v (by simp) n7049_0_0t1
private theorem n7049_0_0j2 : SpanFeatureComponent (atomOwner ⟨7049,by decide⟩) 131 (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7049_0_0v (by simp) n7049_0_0t2
private theorem n7049_0_0j3 : SpanFeatureComponent (atomOwner ⟨7049,by decide⟩) 131 (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7049_0_0v (by simp) n7049_0_0t3
private theorem n7049_0_0j5 : SpanFeatureComponent (atomOwner ⟨7049,by decide⟩) 131 (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7049_0_0v (by simp) n7049_0_0t5
private theorem n7049_0_0j6 : SpanFeatureComponent (atomOwner ⟨7049,by decide⟩) 131 (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7049_0_0v (fun _ => activeSpan131) n7049_0_0t6
private theorem n7049_0_0j7 : SpanFeatureComponent (atomOwner ⟨7049,by decide⟩) 131 (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7049_0_0v (by simp) n7049_0_0t7
private theorem n7049_0_0j8 : SpanFeatureComponent (atomOwner ⟨7049,by decide⟩) 131 (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7049_0_0v (by simp) n7049_0_0t8
private theorem n7049_0_0j9 : SpanFeatureComponent (atomOwner ⟨7049,by decide⟩) 131 (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7049_0_0v (by simp) n7049_0_0t9
private theorem n7049_0_0j4 : SpanFeatureComponent (atomOwner ⟨7049,by decide⟩) 131 (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7049_valid endpointValue7050_valid endpointPass7049_4
private theorem n7049_0_0j10 : SpanFeatureComponent (atomOwner ⟨7049,by decide⟩) 131 (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7049_valid endpointValue7050_valid endpointPass7049_10
theorem atomReplay7049 : Numerics.SpanFeatureBounds (atomOwner ⟨7049,by decide⟩) (atomSpan ⟨7049,by decide⟩) (atomLeft ⟨7049,by decide⟩) (atomRight ⟨7049,by decide⟩) := by
  have hs : atomSpan ⟨7049,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7049,by decide⟩ = (⟨3721093937,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7049,by decide⟩ = (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7049_0_0j0
  · exact n7049_0_0j1
  · exact n7049_0_0j2
  · exact n7049_0_0j3
  · exact n7049_0_0j4
  · exact n7049_0_0j5
  · exact n7049_0_0j6
  · exact n7049_0_0j7
  · exact n7049_0_0j8
  · exact n7049_0_0j9
  · exact n7049_0_0j10
private theorem n7050_0_0j0 : SpanFeatureComponent (atomOwner ⟨7050,by decide⟩) 131 (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) (⟨908497,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7050_0_0v (by simp) n7050_0_0t0
private theorem n7050_0_0j1 : SpanFeatureComponent (atomOwner ⟨7050,by decide⟩) 131 (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) (⟨908497,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7050_0_0v (by simp) n7050_0_0t1
private theorem n7050_0_0j2 : SpanFeatureComponent (atomOwner ⟨7050,by decide⟩) 131 (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) (⟨908497,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7050_0_0v (by simp) n7050_0_0t2
private theorem n7050_0_0j3 : SpanFeatureComponent (atomOwner ⟨7050,by decide⟩) 131 (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) (⟨908497,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7050_0_0v (by simp) n7050_0_0t3
private theorem n7050_0_0j5 : SpanFeatureComponent (atomOwner ⟨7050,by decide⟩) 131 (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) (⟨908497,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7050_0_0v (by simp) n7050_0_0t5
private theorem n7050_0_0j6 : SpanFeatureComponent (atomOwner ⟨7050,by decide⟩) 131 (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) (⟨908497,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7050_0_0v (fun _ => activeSpan131) n7050_0_0t6
private theorem n7050_0_0j7 : SpanFeatureComponent (atomOwner ⟨7050,by decide⟩) 131 (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) (⟨908497,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7050_0_0v (by simp) n7050_0_0t7
private theorem n7050_0_0j8 : SpanFeatureComponent (atomOwner ⟨7050,by decide⟩) 131 (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) (⟨908497,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7050_0_0v (by simp) n7050_0_0t8
private theorem n7050_0_0j9 : SpanFeatureComponent (atomOwner ⟨7050,by decide⟩) 131 (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) (⟨908497,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7050_0_0v (by simp) n7050_0_0t9
private theorem n7050_0_0j4 : SpanFeatureComponent (atomOwner ⟨7050,by decide⟩) 131 (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) (⟨908497,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7050_valid endpointValue7051_valid endpointPass7050_4
private theorem n7050_0_0j10 : SpanFeatureComponent (atomOwner ⟨7050,by decide⟩) 131 (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) (⟨908497,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7050_valid endpointValue7051_valid endpointPass7050_10
theorem atomReplay7050 : Numerics.SpanFeatureBounds (atomOwner ⟨7050,by decide⟩) (atomSpan ⟨7050,by decide⟩) (atomLeft ⟨7050,by decide⟩) (atomRight ⟨7050,by decide⟩) := by
  have hs : atomSpan ⟨7050,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7050,by decide⟩ = (⟨1102562611,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7050,by decide⟩ = (⟨908497,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7050_0_0j0
  · exact n7050_0_0j1
  · exact n7050_0_0j2
  · exact n7050_0_0j3
  · exact n7050_0_0j4
  · exact n7050_0_0j5
  · exact n7050_0_0j6
  · exact n7050_0_0j7
  · exact n7050_0_0j8
  · exact n7050_0_0j9
  · exact n7050_0_0j10
private theorem n7051_0_0j0 : SpanFeatureComponent (atomOwner ⟨7051,by decide⟩) 131 (⟨908497,1382400,by decide,by decide⟩ : ℚ) (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7051_0_0v (by simp) n7051_0_0t0
private theorem n7051_0_0j1 : SpanFeatureComponent (atomOwner ⟨7051,by decide⟩) 131 (⟨908497,1382400,by decide,by decide⟩ : ℚ) (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7051_0_0v (by simp) n7051_0_0t1
private theorem n7051_0_0j2 : SpanFeatureComponent (atomOwner ⟨7051,by decide⟩) 131 (⟨908497,1382400,by decide,by decide⟩ : ℚ) (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7051_0_0v (by simp) n7051_0_0t2
private theorem n7051_0_0j3 : SpanFeatureComponent (atomOwner ⟨7051,by decide⟩) 131 (⟨908497,1382400,by decide,by decide⟩ : ℚ) (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7051_0_0v (by simp) n7051_0_0t3
private theorem n7051_0_0j5 : SpanFeatureComponent (atomOwner ⟨7051,by decide⟩) 131 (⟨908497,1382400,by decide,by decide⟩ : ℚ) (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7051_0_0v (by simp) n7051_0_0t5
private theorem n7051_0_0j6 : SpanFeatureComponent (atomOwner ⟨7051,by decide⟩) 131 (⟨908497,1382400,by decide,by decide⟩ : ℚ) (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7051_0_0v (fun _ => activeSpan131) n7051_0_0t6
private theorem n7051_0_0j7 : SpanFeatureComponent (atomOwner ⟨7051,by decide⟩) 131 (⟨908497,1382400,by decide,by decide⟩ : ℚ) (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7051_0_0v (by simp) n7051_0_0t7
private theorem n7051_0_0j8 : SpanFeatureComponent (atomOwner ⟨7051,by decide⟩) 131 (⟨908497,1382400,by decide,by decide⟩ : ℚ) (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7051_0_0v (by simp) n7051_0_0t8
private theorem n7051_0_0j9 : SpanFeatureComponent (atomOwner ⟨7051,by decide⟩) 131 (⟨908497,1382400,by decide,by decide⟩ : ℚ) (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7051_0_0v (by simp) n7051_0_0t9
private theorem n7051_0_0j4 : SpanFeatureComponent (atomOwner ⟨7051,by decide⟩) 131 (⟨908497,1382400,by decide,by decide⟩ : ℚ) (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7051_valid endpointValue7052_valid endpointPass7051_4
private theorem n7051_0_0j10 : SpanFeatureComponent (atomOwner ⟨7051,by decide⟩) 131 (⟨908497,1382400,by decide,by decide⟩ : ℚ) (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7051_valid endpointValue7052_valid endpointPass7051_10
theorem atomReplay7051 : Numerics.SpanFeatureBounds (atomOwner ⟨7051,by decide⟩) (atomSpan ⟨7051,by decide⟩) (atomLeft ⟨7051,by decide⟩) (atomRight ⟨7051,by decide⟩) := by
  have hs : atomSpan ⟨7051,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7051,by decide⟩ = (⟨908497,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7051,by decide⟩ = (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7051_0_0j0
  · exact n7051_0_0j1
  · exact n7051_0_0j2
  · exact n7051_0_0j3
  · exact n7051_0_0j4
  · exact n7051_0_0j5
  · exact n7051_0_0j6
  · exact n7051_0_0j7
  · exact n7051_0_0j8
  · exact n7051_0_0j9
  · exact n7051_0_0j10
private theorem n7052_0_0j0 : SpanFeatureComponent (atomOwner ⟨7052,by decide⟩) 131 (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) (⟨137826429,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7052_0_0v (by simp) n7052_0_0t0
private theorem n7052_0_0j1 : SpanFeatureComponent (atomOwner ⟨7052,by decide⟩) 131 (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) (⟨137826429,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7052_0_0v (by simp) n7052_0_0t1
private theorem n7052_0_0j2 : SpanFeatureComponent (atomOwner ⟨7052,by decide⟩) 131 (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) (⟨137826429,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7052_0_0v (by simp) n7052_0_0t2
private theorem n7052_0_0j3 : SpanFeatureComponent (atomOwner ⟨7052,by decide⟩) 131 (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) (⟨137826429,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7052_0_0v (by simp) n7052_0_0t3
private theorem n7052_0_0j5 : SpanFeatureComponent (atomOwner ⟨7052,by decide⟩) 131 (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) (⟨137826429,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7052_0_0v (by simp) n7052_0_0t5
private theorem n7052_0_0j6 : SpanFeatureComponent (atomOwner ⟨7052,by decide⟩) 131 (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) (⟨137826429,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7052_0_0v (fun _ => activeSpan131) n7052_0_0t6
private theorem n7052_0_0j7 : SpanFeatureComponent (atomOwner ⟨7052,by decide⟩) 131 (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) (⟨137826429,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7052_0_0v (by simp) n7052_0_0t7
private theorem n7052_0_0j8 : SpanFeatureComponent (atomOwner ⟨7052,by decide⟩) 131 (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) (⟨137826429,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7052_0_0v (by simp) n7052_0_0t8
private theorem n7052_0_0j9 : SpanFeatureComponent (atomOwner ⟨7052,by decide⟩) 131 (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) (⟨137826429,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7052_0_0v (by simp) n7052_0_0t9
private theorem n7052_0_0j4 : SpanFeatureComponent (atomOwner ⟨7052,by decide⟩) 131 (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) (⟨137826429,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7052_valid endpointValue7053_valid endpointPass7052_4
private theorem n7052_0_0j10 : SpanFeatureComponent (atomOwner ⟨7052,by decide⟩) 131 (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) (⟨137826429,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7052_valid endpointValue7053_valid endpointPass7052_10
theorem atomReplay7052 : Numerics.SpanFeatureBounds (atomOwner ⟨7052,by decide⟩) (atomSpan ⟨7052,by decide⟩) (atomLeft ⟨7052,by decide⟩) (atomRight ⟨7052,by decide⟩) := by
  have hs : atomSpan ⟨7052,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7052,by decide⟩ = (⟨29770069087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7052,by decide⟩ = (⟨137826429,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7052_0_0j0
  · exact n7052_0_0j1
  · exact n7052_0_0j2
  · exact n7052_0_0j3
  · exact n7052_0_0j4
  · exact n7052_0_0j5
  · exact n7052_0_0j6
  · exact n7052_0_0j7
  · exact n7052_0_0j8
  · exact n7052_0_0j9
  · exact n7052_0_0j10
private theorem n7053_0_0j0 : SpanFeatureComponent (atomOwner ⟨7053,by decide⟩) 131 (⟨137826429,209715200,by decide,by decide⟩ : ℚ) (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7053_0_0v (by simp) n7053_0_0t0
private theorem n7053_0_0j1 : SpanFeatureComponent (atomOwner ⟨7053,by decide⟩) 131 (⟨137826429,209715200,by decide,by decide⟩ : ℚ) (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7053_0_0v (by simp) n7053_0_0t1
private theorem n7053_0_0j2 : SpanFeatureComponent (atomOwner ⟨7053,by decide⟩) 131 (⟨137826429,209715200,by decide,by decide⟩ : ℚ) (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7053_0_0v (by simp) n7053_0_0t2
private theorem n7053_0_0j3 : SpanFeatureComponent (atomOwner ⟨7053,by decide⟩) 131 (⟨137826429,209715200,by decide,by decide⟩ : ℚ) (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7053_0_0v (by simp) n7053_0_0t3
private theorem n7053_0_0j5 : SpanFeatureComponent (atomOwner ⟨7053,by decide⟩) 131 (⟨137826429,209715200,by decide,by decide⟩ : ℚ) (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7053_0_0v (by simp) n7053_0_0t5
private theorem n7053_0_0j6 : SpanFeatureComponent (atomOwner ⟨7053,by decide⟩) 131 (⟨137826429,209715200,by decide,by decide⟩ : ℚ) (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7053_0_0v (fun _ => activeSpan131) n7053_0_0t6
private theorem n7053_0_0j7 : SpanFeatureComponent (atomOwner ⟨7053,by decide⟩) 131 (⟨137826429,209715200,by decide,by decide⟩ : ℚ) (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7053_0_0v (by simp) n7053_0_0t7
private theorem n7053_0_0j8 : SpanFeatureComponent (atomOwner ⟨7053,by decide⟩) 131 (⟨137826429,209715200,by decide,by decide⟩ : ℚ) (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7053_0_0v (by simp) n7053_0_0t8
private theorem n7053_0_0j9 : SpanFeatureComponent (atomOwner ⟨7053,by decide⟩) 131 (⟨137826429,209715200,by decide,by decide⟩ : ℚ) (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7053_0_0v (by simp) n7053_0_0t9
private theorem n7053_0_0j4 : SpanFeatureComponent (atomOwner ⟨7053,by decide⟩) 131 (⟨137826429,209715200,by decide,by decide⟩ : ℚ) (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7053_valid endpointValue7054_valid endpointPass7053_4
private theorem n7053_0_0j10 : SpanFeatureComponent (atomOwner ⟨7053,by decide⟩) 131 (⟨137826429,209715200,by decide,by decide⟩ : ℚ) (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7053_valid endpointValue7054_valid endpointPass7053_10
theorem atomReplay7053 : Numerics.SpanFeatureBounds (atomOwner ⟨7053,by decide⟩) (atomSpan ⟨7053,by decide⟩) (atomLeft ⟨7053,by decide⟩) (atomRight ⟨7053,by decide⟩) := by
  have hs : atomSpan ⟨7053,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7053,by decide⟩ = (⟨137826429,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7053,by decide⟩ = (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7053_0_0j0
  · exact n7053_0_0j1
  · exact n7053_0_0j2
  · exact n7053_0_0j3
  · exact n7053_0_0j4
  · exact n7053_0_0j5
  · exact n7053_0_0j6
  · exact n7053_0_0j7
  · exact n7053_0_0j8
  · exact n7053_0_0j9
  · exact n7053_0_0j10
private theorem n7054_0_0j0 : SpanFeatureComponent (atomOwner ⟨7054,by decide⟩) 131 (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) (⟨465177943,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7054_0_0v (by simp) n7054_0_0t0
private theorem n7054_0_0j1 : SpanFeatureComponent (atomOwner ⟨7054,by decide⟩) 131 (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) (⟨465177943,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7054_0_0v (by simp) n7054_0_0t1
private theorem n7054_0_0j2 : SpanFeatureComponent (atomOwner ⟨7054,by decide⟩) 131 (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) (⟨465177943,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7054_0_0v (by simp) n7054_0_0t2
private theorem n7054_0_0j3 : SpanFeatureComponent (atomOwner ⟨7054,by decide⟩) 131 (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) (⟨465177943,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7054_0_0v (by simp) n7054_0_0t3
private theorem n7054_0_0j5 : SpanFeatureComponent (atomOwner ⟨7054,by decide⟩) 131 (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) (⟨465177943,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7054_0_0v (by simp) n7054_0_0t5
private theorem n7054_0_0j6 : SpanFeatureComponent (atomOwner ⟨7054,by decide⟩) 131 (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) (⟨465177943,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7054_0_0v (fun _ => activeSpan131) n7054_0_0t6
private theorem n7054_0_0j7 : SpanFeatureComponent (atomOwner ⟨7054,by decide⟩) 131 (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) (⟨465177943,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7054_0_0v (by simp) n7054_0_0t7
private theorem n7054_0_0j8 : SpanFeatureComponent (atomOwner ⟨7054,by decide⟩) 131 (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) (⟨465177943,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7054_0_0v (by simp) n7054_0_0t8
private theorem n7054_0_0j9 : SpanFeatureComponent (atomOwner ⟨7054,by decide⟩) 131 (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) (⟨465177943,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7054_0_0v (by simp) n7054_0_0t9
private theorem n7054_0_0j4 : SpanFeatureComponent (atomOwner ⟨7054,by decide⟩) 131 (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) (⟨465177943,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7054_valid endpointValue7055_valid endpointPass7054_4
private theorem n7054_0_0j10 : SpanFeatureComponent (atomOwner ⟨7054,by decide⟩) 131 (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) (⟨465177943,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7054_valid endpointValue7055_valid endpointPass7054_10
theorem atomReplay7054 : Numerics.SpanFeatureBounds (atomOwner ⟨7054,by decide⟩) (atomSpan ⟨7054,by decide⟩) (atomLeft ⟨7054,by decide⟩) (atomRight ⟨7054,by decide⟩) := by
  have hs : atomSpan ⟨7054,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7054,by decide⟩ = (⟨29770948421,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7054,by decide⟩ = (⟨465177943,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7054_0_0j0
  · exact n7054_0_0j1
  · exact n7054_0_0j2
  · exact n7054_0_0j3
  · exact n7054_0_0j4
  · exact n7054_0_0j5
  · exact n7054_0_0j6
  · exact n7054_0_0j7
  · exact n7054_0_0j8
  · exact n7054_0_0j9
  · exact n7054_0_0j10
private theorem n7055_0_0j0 : SpanFeatureComponent (atomOwner ⟨7055,by decide⟩) 131 (⟨465177943,707788800,by decide,by decide⟩ : ℚ) (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7055_0_0v (by simp) n7055_0_0t0
private theorem n7055_0_0j1 : SpanFeatureComponent (atomOwner ⟨7055,by decide⟩) 131 (⟨465177943,707788800,by decide,by decide⟩ : ℚ) (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7055_0_0v (by simp) n7055_0_0t1
private theorem n7055_0_0j2 : SpanFeatureComponent (atomOwner ⟨7055,by decide⟩) 131 (⟨465177943,707788800,by decide,by decide⟩ : ℚ) (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7055_0_0v (by simp) n7055_0_0t2
private theorem n7055_0_0j3 : SpanFeatureComponent (atomOwner ⟨7055,by decide⟩) 131 (⟨465177943,707788800,by decide,by decide⟩ : ℚ) (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7055_0_0v (by simp) n7055_0_0t3
private theorem n7055_0_0j5 : SpanFeatureComponent (atomOwner ⟨7055,by decide⟩) 131 (⟨465177943,707788800,by decide,by decide⟩ : ℚ) (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7055_0_0v (by simp) n7055_0_0t5
private theorem n7055_0_0j6 : SpanFeatureComponent (atomOwner ⟨7055,by decide⟩) 131 (⟨465177943,707788800,by decide,by decide⟩ : ℚ) (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7055_0_0v (fun _ => activeSpan131) n7055_0_0t6
private theorem n7055_0_0j7 : SpanFeatureComponent (atomOwner ⟨7055,by decide⟩) 131 (⟨465177943,707788800,by decide,by decide⟩ : ℚ) (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7055_0_0v (by simp) n7055_0_0t7
private theorem n7055_0_0j8 : SpanFeatureComponent (atomOwner ⟨7055,by decide⟩) 131 (⟨465177943,707788800,by decide,by decide⟩ : ℚ) (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7055_0_0v (by simp) n7055_0_0t8
private theorem n7055_0_0j9 : SpanFeatureComponent (atomOwner ⟨7055,by decide⟩) 131 (⟨465177943,707788800,by decide,by decide⟩ : ℚ) (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7055_0_0v (by simp) n7055_0_0t9
private theorem n7055_0_0j4 : SpanFeatureComponent (atomOwner ⟨7055,by decide⟩) 131 (⟨465177943,707788800,by decide,by decide⟩ : ℚ) (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7055_valid endpointValue7056_valid endpointPass7055_4
private theorem n7055_0_0j10 : SpanFeatureComponent (atomOwner ⟨7055,by decide⟩) 131 (⟨465177943,707788800,by decide,by decide⟩ : ℚ) (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7055_valid endpointValue7056_valid endpointPass7055_10
theorem atomReplay7055 : Numerics.SpanFeatureBounds (atomOwner ⟨7055,by decide⟩) (atomSpan ⟨7055,by decide⟩) (atomLeft ⟨7055,by decide⟩) (atomRight ⟨7055,by decide⟩) := by
  have hs : atomSpan ⟨7055,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7055,by decide⟩ = (⟨465177943,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7055,by decide⟩ = (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7055_0_0j0
  · exact n7055_0_0j1
  · exact n7055_0_0j2
  · exact n7055_0_0j3
  · exact n7055_0_0j4
  · exact n7055_0_0j5
  · exact n7055_0_0j6
  · exact n7055_0_0j7
  · exact n7055_0_0j8
  · exact n7055_0_0j9
  · exact n7055_0_0j10
private theorem n7056_0_0j0 : SpanFeatureComponent (atomOwner ⟨7056,by decide⟩) 131 (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7056_0_0v (by simp) n7056_0_0t0
private theorem n7056_0_0j1 : SpanFeatureComponent (atomOwner ⟨7056,by decide⟩) 131 (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7056_0_0v (by simp) n7056_0_0t1
private theorem n7056_0_0j2 : SpanFeatureComponent (atomOwner ⟨7056,by decide⟩) 131 (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7056_0_0v (by simp) n7056_0_0t2
private theorem n7056_0_0j3 : SpanFeatureComponent (atomOwner ⟨7056,by decide⟩) 131 (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7056_0_0v (by simp) n7056_0_0t3
private theorem n7056_0_0j5 : SpanFeatureComponent (atomOwner ⟨7056,by decide⟩) 131 (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7056_0_0v (by simp) n7056_0_0t5
private theorem n7056_0_0j6 : SpanFeatureComponent (atomOwner ⟨7056,by decide⟩) 131 (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7056_0_0v (fun _ => activeSpan131) n7056_0_0t6
private theorem n7056_0_0j7 : SpanFeatureComponent (atomOwner ⟨7056,by decide⟩) 131 (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7056_0_0v (by simp) n7056_0_0t7
private theorem n7056_0_0j8 : SpanFeatureComponent (atomOwner ⟨7056,by decide⟩) 131 (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7056_0_0v (by simp) n7056_0_0t8
private theorem n7056_0_0j9 : SpanFeatureComponent (atomOwner ⟨7056,by decide⟩) 131 (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7056_0_0v (by simp) n7056_0_0t9
private theorem n7056_0_0j4 : SpanFeatureComponent (atomOwner ⟨7056,by decide⟩) 131 (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7056_valid endpointValue7057_valid endpointPass7056_4
private theorem n7056_0_0j10 : SpanFeatureComponent (atomOwner ⟨7056,by decide⟩) 131 (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7056_valid endpointValue7057_valid endpointPass7056_10
theorem atomReplay7056 : Numerics.SpanFeatureBounds (atomOwner ⟨7056,by decide⟩) (atomSpan ⟨7056,by decide⟩) (atomLeft ⟨7056,by decide⟩) (atomRight ⟨7056,by decide⟩) := by
  have hs : atomSpan ⟨7056,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7056,by decide⟩ = (⟨1102660313,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7056,by decide⟩ = (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7056_0_0j0
  · exact n7056_0_0j1
  · exact n7056_0_0j2
  · exact n7056_0_0j3
  · exact n7056_0_0j4
  · exact n7056_0_0j5
  · exact n7056_0_0j6
  · exact n7056_0_0j7
  · exact n7056_0_0j8
  · exact n7056_0_0j9
  · exact n7056_0_0j10
private theorem n7057_0_0j0 : SpanFeatureComponent (atomOwner ⟨7057,by decide⟩) 131 (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7057_0_0v (by simp) n7057_0_0t0
private theorem n7057_0_0j1 : SpanFeatureComponent (atomOwner ⟨7057,by decide⟩) 131 (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7057_0_0v (by simp) n7057_0_0t1
private theorem n7057_0_0j2 : SpanFeatureComponent (atomOwner ⟨7057,by decide⟩) 131 (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7057_0_0v (by simp) n7057_0_0t2
private theorem n7057_0_0j3 : SpanFeatureComponent (atomOwner ⟨7057,by decide⟩) 131 (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7057_0_0v (by simp) n7057_0_0t3
private theorem n7057_0_0j5 : SpanFeatureComponent (atomOwner ⟨7057,by decide⟩) 131 (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7057_0_0v (by simp) n7057_0_0t5
private theorem n7057_0_0j6 : SpanFeatureComponent (atomOwner ⟨7057,by decide⟩) 131 (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7057_0_0v (fun _ => activeSpan131) n7057_0_0t6
private theorem n7057_0_0j7 : SpanFeatureComponent (atomOwner ⟨7057,by decide⟩) 131 (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7057_0_0v (by simp) n7057_0_0t7
private theorem n7057_0_0j8 : SpanFeatureComponent (atomOwner ⟨7057,by decide⟩) 131 (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7057_0_0v (by simp) n7057_0_0t8
private theorem n7057_0_0j9 : SpanFeatureComponent (atomOwner ⟨7057,by decide⟩) 131 (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7057_0_0v (by simp) n7057_0_0t9
private theorem n7057_0_0j4 : SpanFeatureComponent (atomOwner ⟨7057,by decide⟩) 131 (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7057_valid endpointValue7058_valid endpointPass7057_4
private theorem n7057_0_0j10 : SpanFeatureComponent (atomOwner ⟨7057,by decide⟩) 131 (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7057_valid endpointValue7058_valid endpointPass7057_10
theorem atomReplay7057 : Numerics.SpanFeatureBounds (atomOwner ⟨7057,by decide⟩) (atomSpan ⟨7057,by decide⟩) (atomLeft ⟨7057,by decide⟩) (atomRight ⟨7057,by decide⟩) := by
  have hs : atomSpan ⟨7057,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7057,by decide⟩ = (⟨3721533589,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7057,by decide⟩ = (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7057_0_0j0
  · exact n7057_0_0j1
  · exact n7057_0_0j2
  · exact n7057_0_0j3
  · exact n7057_0_0j4
  · exact n7057_0_0j5
  · exact n7057_0_0j6
  · exact n7057_0_0j7
  · exact n7057_0_0j8
  · exact n7057_0_0j9
  · exact n7057_0_0j10
private theorem n7058_0_0j0 : SpanFeatureComponent (atomOwner ⟨7058,by decide⟩) 131 (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) (⟨2153729,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7058_0_0v (by simp) n7058_0_0t0
private theorem n7058_0_0j1 : SpanFeatureComponent (atomOwner ⟨7058,by decide⟩) 131 (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) (⟨2153729,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7058_0_0v (by simp) n7058_0_0t1
private theorem n7058_0_0j2 : SpanFeatureComponent (atomOwner ⟨7058,by decide⟩) 131 (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) (⟨2153729,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7058_0_0v (by simp) n7058_0_0t2
private theorem n7058_0_0j3 : SpanFeatureComponent (atomOwner ⟨7058,by decide⟩) 131 (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) (⟨2153729,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7058_0_0v (by simp) n7058_0_0t3
private theorem n7058_0_0j5 : SpanFeatureComponent (atomOwner ⟨7058,by decide⟩) 131 (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) (⟨2153729,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7058_0_0v (by simp) n7058_0_0t5
private theorem n7058_0_0j6 : SpanFeatureComponent (atomOwner ⟨7058,by decide⟩) 131 (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) (⟨2153729,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7058_0_0v (fun _ => activeSpan131) n7058_0_0t6
private theorem n7058_0_0j7 : SpanFeatureComponent (atomOwner ⟨7058,by decide⟩) 131 (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) (⟨2153729,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7058_0_0v (by simp) n7058_0_0t7
private theorem n7058_0_0j8 : SpanFeatureComponent (atomOwner ⟨7058,by decide⟩) 131 (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) (⟨2153729,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7058_0_0v (by simp) n7058_0_0t8
private theorem n7058_0_0j9 : SpanFeatureComponent (atomOwner ⟨7058,by decide⟩) 131 (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) (⟨2153729,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7058_0_0v (by simp) n7058_0_0t9
private theorem n7058_0_0j4 : SpanFeatureComponent (atomOwner ⟨7058,by decide⟩) 131 (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) (⟨2153729,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7058_valid endpointValue7059_valid endpointPass7058_4
private theorem n7058_0_0j10 : SpanFeatureComponent (atomOwner ⟨7058,by decide⟩) 131 (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) (⟨2153729,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7058_valid endpointValue7059_valid endpointPass7058_10
theorem atomReplay7058 : Numerics.SpanFeatureBounds (atomOwner ⟨7058,by decide⟩) (atomSpan ⟨7058,by decide⟩) (atomLeft ⟨7058,by decide⟩) (atomRight ⟨7058,by decide⟩) := by
  have hs : atomSpan ⟨7058,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7058,by decide⟩ = (⟨29772709129,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7058,by decide⟩ = (⟨2153729,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7058_0_0j0
  · exact n7058_0_0j1
  · exact n7058_0_0j2
  · exact n7058_0_0j3
  · exact n7058_0_0j4
  · exact n7058_0_0j5
  · exact n7058_0_0j6
  · exact n7058_0_0j7
  · exact n7058_0_0j8
  · exact n7058_0_0j9
  · exact n7058_0_0j10
private theorem n7059_0_0j0 : SpanFeatureComponent (atomOwner ⟨7059,by decide⟩) 131 (⟨2153729,3276800,by decide,by decide⟩ : ℚ) (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7059_0_0v (by simp) n7059_0_0t0
private theorem n7059_0_0j1 : SpanFeatureComponent (atomOwner ⟨7059,by decide⟩) 131 (⟨2153729,3276800,by decide,by decide⟩ : ℚ) (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7059_0_0v (by simp) n7059_0_0t1
private theorem n7059_0_0j2 : SpanFeatureComponent (atomOwner ⟨7059,by decide⟩) 131 (⟨2153729,3276800,by decide,by decide⟩ : ℚ) (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7059_0_0v (by simp) n7059_0_0t2
private theorem n7059_0_0j3 : SpanFeatureComponent (atomOwner ⟨7059,by decide⟩) 131 (⟨2153729,3276800,by decide,by decide⟩ : ℚ) (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7059_0_0v (by simp) n7059_0_0t3
private theorem n7059_0_0j5 : SpanFeatureComponent (atomOwner ⟨7059,by decide⟩) 131 (⟨2153729,3276800,by decide,by decide⟩ : ℚ) (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7059_0_0v (by simp) n7059_0_0t5
private theorem n7059_0_0j6 : SpanFeatureComponent (atomOwner ⟨7059,by decide⟩) 131 (⟨2153729,3276800,by decide,by decide⟩ : ℚ) (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7059_0_0v (fun _ => activeSpan131) n7059_0_0t6
private theorem n7059_0_0j7 : SpanFeatureComponent (atomOwner ⟨7059,by decide⟩) 131 (⟨2153729,3276800,by decide,by decide⟩ : ℚ) (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7059_0_0v (by simp) n7059_0_0t7
private theorem n7059_0_0j8 : SpanFeatureComponent (atomOwner ⟨7059,by decide⟩) 131 (⟨2153729,3276800,by decide,by decide⟩ : ℚ) (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7059_0_0v (by simp) n7059_0_0t8
private theorem n7059_0_0j9 : SpanFeatureComponent (atomOwner ⟨7059,by decide⟩) 131 (⟨2153729,3276800,by decide,by decide⟩ : ℚ) (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7059_0_0v (by simp) n7059_0_0t9
private theorem n7059_0_0j4 : SpanFeatureComponent (atomOwner ⟨7059,by decide⟩) 131 (⟨2153729,3276800,by decide,by decide⟩ : ℚ) (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7059_valid endpointValue7060_valid endpointPass7059_4
private theorem n7059_0_0j10 : SpanFeatureComponent (atomOwner ⟨7059,by decide⟩) 131 (⟨2153729,3276800,by decide,by decide⟩ : ℚ) (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7059_valid endpointValue7060_valid endpointPass7059_10
theorem atomReplay7059 : Numerics.SpanFeatureBounds (atomOwner ⟨7059,by decide⟩) (atomSpan ⟨7059,by decide⟩) (atomLeft ⟨7059,by decide⟩) (atomRight ⟨7059,by decide⟩) := by
  have hs : atomSpan ⟨7059,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7059,by decide⟩ = (⟨2153729,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7059,by decide⟩ = (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7059_0_0j0
  · exact n7059_0_0j1
  · exact n7059_0_0j2
  · exact n7059_0_0j3
  · exact n7059_0_0j4
  · exact n7059_0_0j5
  · exact n7059_0_0j6
  · exact n7059_0_0j7
  · exact n7059_0_0j8
  · exact n7059_0_0j9
  · exact n7059_0_0j10
private theorem n7060_0_0j0 : SpanFeatureComponent (atomOwner ⟨7060,by decide⟩) 131 (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7060_0_0v (by simp) n7060_0_0t0
private theorem n7060_0_0j1 : SpanFeatureComponent (atomOwner ⟨7060,by decide⟩) 131 (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7060_0_0v (by simp) n7060_0_0t1
private theorem n7060_0_0j2 : SpanFeatureComponent (atomOwner ⟨7060,by decide⟩) 131 (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7060_0_0v (by simp) n7060_0_0t2
private theorem n7060_0_0j3 : SpanFeatureComponent (atomOwner ⟨7060,by decide⟩) 131 (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7060_0_0v (by simp) n7060_0_0t3
private theorem n7060_0_0j5 : SpanFeatureComponent (atomOwner ⟨7060,by decide⟩) 131 (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7060_0_0v (by simp) n7060_0_0t5
private theorem n7060_0_0j6 : SpanFeatureComponent (atomOwner ⟨7060,by decide⟩) 131 (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7060_0_0v (fun _ => activeSpan131) n7060_0_0t6
private theorem n7060_0_0j7 : SpanFeatureComponent (atomOwner ⟨7060,by decide⟩) 131 (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7060_0_0v (by simp) n7060_0_0t7
private theorem n7060_0_0j8 : SpanFeatureComponent (atomOwner ⟨7060,by decide⟩) 131 (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7060_0_0v (by simp) n7060_0_0t8
private theorem n7060_0_0j9 : SpanFeatureComponent (atomOwner ⟨7060,by decide⟩) 131 (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7060_0_0v (by simp) n7060_0_0t9
private theorem n7060_0_0j4 : SpanFeatureComponent (atomOwner ⟨7060,by decide⟩) 131 (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7060_valid endpointValue7061_valid endpointPass7060_4
private theorem n7060_0_0j10 : SpanFeatureComponent (atomOwner ⟨7060,by decide⟩) 131 (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7060_valid endpointValue7061_valid endpointPass7060_10
theorem atomReplay7060 : Numerics.SpanFeatureBounds (atomOwner ⟨7060,by decide⟩) (atomSpan ⟨7060,by decide⟩) (atomLeft ⟨7060,by decide⟩) (atomRight ⟨7060,by decide⟩) := by
  have hs : atomSpan ⟨7060,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7060,by decide⟩ = (⟨29773590407,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7060,by decide⟩ = (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7060_0_0j0
  · exact n7060_0_0j1
  · exact n7060_0_0j2
  · exact n7060_0_0j3
  · exact n7060_0_0j4
  · exact n7060_0_0j5
  · exact n7060_0_0j6
  · exact n7060_0_0j7
  · exact n7060_0_0j8
  · exact n7060_0_0j9
  · exact n7060_0_0j10
private theorem n7061_0_0j0 : SpanFeatureComponent (atomOwner ⟨7061,by decide⟩) 131 (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7061_0_0v (by simp) n7061_0_0t0
private theorem n7061_0_0j1 : SpanFeatureComponent (atomOwner ⟨7061,by decide⟩) 131 (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7061_0_0v (by simp) n7061_0_0t1
private theorem n7061_0_0j2 : SpanFeatureComponent (atomOwner ⟨7061,by decide⟩) 131 (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7061_0_0v (by simp) n7061_0_0t2
private theorem n7061_0_0j3 : SpanFeatureComponent (atomOwner ⟨7061,by decide⟩) 131 (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7061_0_0v (by simp) n7061_0_0t3
private theorem n7061_0_0j5 : SpanFeatureComponent (atomOwner ⟨7061,by decide⟩) 131 (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7061_0_0v (by simp) n7061_0_0t5
private theorem n7061_0_0j6 : SpanFeatureComponent (atomOwner ⟨7061,by decide⟩) 131 (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7061_0_0v (fun _ => activeSpan131) n7061_0_0t6
private theorem n7061_0_0j7 : SpanFeatureComponent (atomOwner ⟨7061,by decide⟩) 131 (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7061_0_0v (by simp) n7061_0_0t7
private theorem n7061_0_0j8 : SpanFeatureComponent (atomOwner ⟨7061,by decide⟩) 131 (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7061_0_0v (by simp) n7061_0_0t8
private theorem n7061_0_0j9 : SpanFeatureComponent (atomOwner ⟨7061,by decide⟩) 131 (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7061_0_0v (by simp) n7061_0_0t9
private theorem n7061_0_0j4 : SpanFeatureComponent (atomOwner ⟨7061,by decide⟩) 131 (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7061_valid endpointValue7062_valid endpointPass7061_4
private theorem n7061_0_0j10 : SpanFeatureComponent (atomOwner ⟨7061,by decide⟩) 131 (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7061_valid endpointValue7062_valid endpointPass7061_10
theorem atomReplay7061 : Numerics.SpanFeatureBounds (atomOwner ⟨7061,by decide⟩) (atomSpan ⟨7061,by decide⟩) (atomLeft ⟨7061,by decide⟩) (atomRight ⟨7061,by decide⟩) := by
  have hs : atomSpan ⟨7061,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7061,by decide⟩ = (⟨3721753907,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7061,by decide⟩ = (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7061_0_0j0
  · exact n7061_0_0j1
  · exact n7061_0_0j2
  · exact n7061_0_0j3
  · exact n7061_0_0j4
  · exact n7061_0_0j5
  · exact n7061_0_0j6
  · exact n7061_0_0j7
  · exact n7061_0_0j8
  · exact n7061_0_0j9
  · exact n7061_0_0j10
private theorem n7062_0_0j0 : SpanFeatureComponent (atomOwner ⟨7062,by decide⟩) 131 (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) (⟨465233021,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7062_0_0v (by simp) n7062_0_0t0
private theorem n7062_0_0j1 : SpanFeatureComponent (atomOwner ⟨7062,by decide⟩) 131 (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) (⟨465233021,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7062_0_0v (by simp) n7062_0_0t1
private theorem n7062_0_0j2 : SpanFeatureComponent (atomOwner ⟨7062,by decide⟩) 131 (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) (⟨465233021,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7062_0_0v (by simp) n7062_0_0t2
private theorem n7062_0_0j3 : SpanFeatureComponent (atomOwner ⟨7062,by decide⟩) 131 (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) (⟨465233021,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7062_0_0v (by simp) n7062_0_0t3
private theorem n7062_0_0j5 : SpanFeatureComponent (atomOwner ⟨7062,by decide⟩) 131 (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) (⟨465233021,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7062_0_0v (by simp) n7062_0_0t5
private theorem n7062_0_0j6 : SpanFeatureComponent (atomOwner ⟨7062,by decide⟩) 131 (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) (⟨465233021,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7062_0_0v (fun _ => activeSpan131) n7062_0_0t6
private theorem n7062_0_0j7 : SpanFeatureComponent (atomOwner ⟨7062,by decide⟩) 131 (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) (⟨465233021,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7062_0_0v (by simp) n7062_0_0t7
private theorem n7062_0_0j8 : SpanFeatureComponent (atomOwner ⟨7062,by decide⟩) 131 (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) (⟨465233021,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7062_0_0v (by simp) n7062_0_0t8
private theorem n7062_0_0j9 : SpanFeatureComponent (atomOwner ⟨7062,by decide⟩) 131 (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) (⟨465233021,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7062_0_0v (by simp) n7062_0_0t9
private theorem n7062_0_0j4 : SpanFeatureComponent (atomOwner ⟨7062,by decide⟩) 131 (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) (⟨465233021,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7062_valid endpointValue7063_valid endpointPass7062_4
private theorem n7062_0_0j10 : SpanFeatureComponent (atomOwner ⟨7062,by decide⟩) 131 (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) (⟨465233021,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7062_valid endpointValue7063_valid endpointPass7062_10
theorem atomReplay7062 : Numerics.SpanFeatureBounds (atomOwner ⟨7062,by decide⟩) (atomSpan ⟨7062,by decide⟩) (atomLeft ⟨7062,by decide⟩) (atomRight ⟨7062,by decide⟩) := by
  have hs : atomSpan ⟨7062,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7062,by decide⟩ = (⟨1102758231,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7062,by decide⟩ = (⟨465233021,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7062_0_0j0
  · exact n7062_0_0j1
  · exact n7062_0_0j2
  · exact n7062_0_0j3
  · exact n7062_0_0j4
  · exact n7062_0_0j5
  · exact n7062_0_0j6
  · exact n7062_0_0j7
  · exact n7062_0_0j8
  · exact n7062_0_0j9
  · exact n7062_0_0j10
private theorem n7063_0_0j0 : SpanFeatureComponent (atomOwner ⟨7063,by decide⟩) 131 (⟨465233021,707788800,by decide,by decide⟩ : ℚ) (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7063_0_0v (by simp) n7063_0_0t0
private theorem n7063_0_0j1 : SpanFeatureComponent (atomOwner ⟨7063,by decide⟩) 131 (⟨465233021,707788800,by decide,by decide⟩ : ℚ) (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7063_0_0v (by simp) n7063_0_0t1
private theorem n7063_0_0j2 : SpanFeatureComponent (atomOwner ⟨7063,by decide⟩) 131 (⟨465233021,707788800,by decide,by decide⟩ : ℚ) (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7063_0_0v (by simp) n7063_0_0t2
private theorem n7063_0_0j3 : SpanFeatureComponent (atomOwner ⟨7063,by decide⟩) 131 (⟨465233021,707788800,by decide,by decide⟩ : ℚ) (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7063_0_0v (by simp) n7063_0_0t3
private theorem n7063_0_0j5 : SpanFeatureComponent (atomOwner ⟨7063,by decide⟩) 131 (⟨465233021,707788800,by decide,by decide⟩ : ℚ) (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7063_0_0v (by simp) n7063_0_0t5
private theorem n7063_0_0j6 : SpanFeatureComponent (atomOwner ⟨7063,by decide⟩) 131 (⟨465233021,707788800,by decide,by decide⟩ : ℚ) (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7063_0_0v (fun _ => activeSpan131) n7063_0_0t6
private theorem n7063_0_0j7 : SpanFeatureComponent (atomOwner ⟨7063,by decide⟩) 131 (⟨465233021,707788800,by decide,by decide⟩ : ℚ) (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7063_0_0v (by simp) n7063_0_0t7
private theorem n7063_0_0j8 : SpanFeatureComponent (atomOwner ⟨7063,by decide⟩) 131 (⟨465233021,707788800,by decide,by decide⟩ : ℚ) (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7063_0_0v (by simp) n7063_0_0t8
private theorem n7063_0_0j9 : SpanFeatureComponent (atomOwner ⟨7063,by decide⟩) 131 (⟨465233021,707788800,by decide,by decide⟩ : ℚ) (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7063_0_0v (by simp) n7063_0_0t9
private theorem n7063_0_0j4 : SpanFeatureComponent (atomOwner ⟨7063,by decide⟩) 131 (⟨465233021,707788800,by decide,by decide⟩ : ℚ) (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7063_valid endpointValue7064_valid endpointPass7063_4
private theorem n7063_0_0j10 : SpanFeatureComponent (atomOwner ⟨7063,by decide⟩) 131 (⟨465233021,707788800,by decide,by decide⟩ : ℚ) (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7063_valid endpointValue7064_valid endpointPass7063_10
theorem atomReplay7063 : Numerics.SpanFeatureBounds (atomOwner ⟨7063,by decide⟩) (atomSpan ⟨7063,by decide⟩) (atomLeft ⟨7063,by decide⟩) (atomRight ⟨7063,by decide⟩) := by
  have hs : atomSpan ⟨7063,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7063,by decide⟩ = (⟨465233021,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7063,by decide⟩ = (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7063_0_0j0
  · exact n7063_0_0j1
  · exact n7063_0_0j2
  · exact n7063_0_0j3
  · exact n7063_0_0j4
  · exact n7063_0_0j5
  · exact n7063_0_0j6
  · exact n7063_0_0j7
  · exact n7063_0_0j8
  · exact n7063_0_0j9
  · exact n7063_0_0j10
private theorem n7064_0_0j0 : SpanFeatureComponent (atomOwner ⟨7064,by decide⟩) 131 (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) (⟨137850907,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7064_0_0v (by simp) n7064_0_0t0
private theorem n7064_0_0j1 : SpanFeatureComponent (atomOwner ⟨7064,by decide⟩) 131 (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) (⟨137850907,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7064_0_0v (by simp) n7064_0_0t1
private theorem n7064_0_0j2 : SpanFeatureComponent (atomOwner ⟨7064,by decide⟩) 131 (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) (⟨137850907,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7064_0_0v (by simp) n7064_0_0t2
private theorem n7064_0_0j3 : SpanFeatureComponent (atomOwner ⟨7064,by decide⟩) 131 (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) (⟨137850907,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7064_0_0v (by simp) n7064_0_0t3
private theorem n7064_0_0j5 : SpanFeatureComponent (atomOwner ⟨7064,by decide⟩) 131 (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) (⟨137850907,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7064_0_0v (by simp) n7064_0_0t5
private theorem n7064_0_0j6 : SpanFeatureComponent (atomOwner ⟨7064,by decide⟩) 131 (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) (⟨137850907,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7064_0_0v (fun _ => activeSpan131) n7064_0_0t6
private theorem n7064_0_0j7 : SpanFeatureComponent (atomOwner ⟨7064,by decide⟩) 131 (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) (⟨137850907,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7064_0_0v (by simp) n7064_0_0t7
private theorem n7064_0_0j8 : SpanFeatureComponent (atomOwner ⟨7064,by decide⟩) 131 (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) (⟨137850907,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7064_0_0v (by simp) n7064_0_0t8
private theorem n7064_0_0j9 : SpanFeatureComponent (atomOwner ⟨7064,by decide⟩) 131 (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) (⟨137850907,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7064_0_0v (by simp) n7064_0_0t9
private theorem n7064_0_0j4 : SpanFeatureComponent (atomOwner ⟨7064,by decide⟩) 131 (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) (⟨137850907,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7064_valid endpointValue7065_valid endpointPass7064_4
private theorem n7064_0_0j10 : SpanFeatureComponent (atomOwner ⟨7064,by decide⟩) 131 (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) (⟨137850907,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7064_valid endpointValue7065_valid endpointPass7064_10
theorem atomReplay7064 : Numerics.SpanFeatureBounds (atomOwner ⟨7064,by decide⟩) (atomSpan ⟨7064,by decide⟩) (atomLeft ⟨7064,by decide⟩) (atomRight ⟨7064,by decide⟩) := by
  have hs : atomSpan ⟨7064,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7064,by decide⟩ = (⟨29775354571,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7064,by decide⟩ = (⟨137850907,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7064_0_0j0
  · exact n7064_0_0j1
  · exact n7064_0_0j2
  · exact n7064_0_0j3
  · exact n7064_0_0j4
  · exact n7064_0_0j5
  · exact n7064_0_0j6
  · exact n7064_0_0j7
  · exact n7064_0_0j8
  · exact n7064_0_0j9
  · exact n7064_0_0j10
private theorem n7065_0_0j0 : SpanFeatureComponent (atomOwner ⟨7065,by decide⟩) 131 (⟨137850907,209715200,by decide,by decide⟩ : ℚ) (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7065_0_0v (by simp) n7065_0_0t0
private theorem n7065_0_0j1 : SpanFeatureComponent (atomOwner ⟨7065,by decide⟩) 131 (⟨137850907,209715200,by decide,by decide⟩ : ℚ) (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7065_0_0v (by simp) n7065_0_0t1
private theorem n7065_0_0j2 : SpanFeatureComponent (atomOwner ⟨7065,by decide⟩) 131 (⟨137850907,209715200,by decide,by decide⟩ : ℚ) (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7065_0_0v (by simp) n7065_0_0t2
private theorem n7065_0_0j3 : SpanFeatureComponent (atomOwner ⟨7065,by decide⟩) 131 (⟨137850907,209715200,by decide,by decide⟩ : ℚ) (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7065_0_0v (by simp) n7065_0_0t3
private theorem n7065_0_0j5 : SpanFeatureComponent (atomOwner ⟨7065,by decide⟩) 131 (⟨137850907,209715200,by decide,by decide⟩ : ℚ) (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7065_0_0v (by simp) n7065_0_0t5
private theorem n7065_0_0j6 : SpanFeatureComponent (atomOwner ⟨7065,by decide⟩) 131 (⟨137850907,209715200,by decide,by decide⟩ : ℚ) (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7065_0_0v (fun _ => activeSpan131) n7065_0_0t6
private theorem n7065_0_0j7 : SpanFeatureComponent (atomOwner ⟨7065,by decide⟩) 131 (⟨137850907,209715200,by decide,by decide⟩ : ℚ) (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7065_0_0v (by simp) n7065_0_0t7
private theorem n7065_0_0j8 : SpanFeatureComponent (atomOwner ⟨7065,by decide⟩) 131 (⟨137850907,209715200,by decide,by decide⟩ : ℚ) (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7065_0_0v (by simp) n7065_0_0t8
private theorem n7065_0_0j9 : SpanFeatureComponent (atomOwner ⟨7065,by decide⟩) 131 (⟨137850907,209715200,by decide,by decide⟩ : ℚ) (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7065_0_0v (by simp) n7065_0_0t9
private theorem n7065_0_0j4 : SpanFeatureComponent (atomOwner ⟨7065,by decide⟩) 131 (⟨137850907,209715200,by decide,by decide⟩ : ℚ) (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7065_valid endpointValue7066_valid endpointPass7065_4
private theorem n7065_0_0j10 : SpanFeatureComponent (atomOwner ⟨7065,by decide⟩) 131 (⟨137850907,209715200,by decide,by decide⟩ : ℚ) (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7065_valid endpointValue7066_valid endpointPass7065_10
theorem atomReplay7065 : Numerics.SpanFeatureBounds (atomOwner ⟨7065,by decide⟩) (atomSpan ⟨7065,by decide⟩) (atomLeft ⟨7065,by decide⟩) (atomRight ⟨7065,by decide⟩) := by
  have hs : atomSpan ⟨7065,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7065,by decide⟩ = (⟨137850907,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7065,by decide⟩ = (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7065_0_0j0
  · exact n7065_0_0j1
  · exact n7065_0_0j2
  · exact n7065_0_0j3
  · exact n7065_0_0j4
  · exact n7065_0_0j5
  · exact n7065_0_0j6
  · exact n7065_0_0j7
  · exact n7065_0_0j8
  · exact n7065_0_0j9
  · exact n7065_0_0j10
private theorem n7066_0_0j0 : SpanFeatureComponent (atomOwner ⟨7066,by decide⟩) 131 (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) (⟨7269697,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7066_0_0v (by simp) n7066_0_0t0
private theorem n7066_0_0j1 : SpanFeatureComponent (atomOwner ⟨7066,by decide⟩) 131 (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) (⟨7269697,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7066_0_0v (by simp) n7066_0_0t1
private theorem n7066_0_0j2 : SpanFeatureComponent (atomOwner ⟨7066,by decide⟩) 131 (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) (⟨7269697,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7066_0_0v (by simp) n7066_0_0t2
private theorem n7066_0_0j3 : SpanFeatureComponent (atomOwner ⟨7066,by decide⟩) 131 (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) (⟨7269697,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7066_0_0v (by simp) n7066_0_0t3
private theorem n7066_0_0j5 : SpanFeatureComponent (atomOwner ⟨7066,by decide⟩) 131 (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) (⟨7269697,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7066_0_0v (by simp) n7066_0_0t5
private theorem n7066_0_0j6 : SpanFeatureComponent (atomOwner ⟨7066,by decide⟩) 131 (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) (⟨7269697,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7066_0_0v (fun _ => activeSpan131) n7066_0_0t6
private theorem n7066_0_0j7 : SpanFeatureComponent (atomOwner ⟨7066,by decide⟩) 131 (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) (⟨7269697,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7066_0_0v (by simp) n7066_0_0t7
private theorem n7066_0_0j8 : SpanFeatureComponent (atomOwner ⟨7066,by decide⟩) 131 (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) (⟨7269697,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7066_0_0v (by simp) n7066_0_0t8
private theorem n7066_0_0j9 : SpanFeatureComponent (atomOwner ⟨7066,by decide⟩) 131 (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) (⟨7269697,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7066_0_0v (by simp) n7066_0_0t9
private theorem n7066_0_0j4 : SpanFeatureComponent (atomOwner ⟨7066,by decide⟩) 131 (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) (⟨7269697,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7066_valid endpointValue7067_valid endpointPass7066_4
private theorem n7066_0_0j10 : SpanFeatureComponent (atomOwner ⟨7066,by decide⟩) 131 (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) (⟨7269697,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7066_valid endpointValue7067_valid endpointPass7066_10
theorem atomReplay7066 : Numerics.SpanFeatureBounds (atomOwner ⟨7066,by decide⟩) (atomSpan ⟨7066,by decide⟩) (atomLeft ⟨7066,by decide⟩) (atomRight ⟨7066,by decide⟩) := by
  have hs : atomSpan ⟨7066,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7066,by decide⟩ = (⟨29776237361,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7066,by decide⟩ = (⟨7269697,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7066_0_0j0
  · exact n7066_0_0j1
  · exact n7066_0_0j2
  · exact n7066_0_0j3
  · exact n7066_0_0j4
  · exact n7066_0_0j5
  · exact n7066_0_0j6
  · exact n7066_0_0j7
  · exact n7066_0_0j8
  · exact n7066_0_0j9
  · exact n7066_0_0j10
private theorem n7067_0_0j0 : SpanFeatureComponent (atomOwner ⟨7067,by decide⟩) 131 (⟨7269697,11059200,by decide,by decide⟩ : ℚ) (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7067_0_0v (by simp) n7067_0_0t0
private theorem n7067_0_0j1 : SpanFeatureComponent (atomOwner ⟨7067,by decide⟩) 131 (⟨7269697,11059200,by decide,by decide⟩ : ℚ) (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7067_0_0v (by simp) n7067_0_0t1
private theorem n7067_0_0j2 : SpanFeatureComponent (atomOwner ⟨7067,by decide⟩) 131 (⟨7269697,11059200,by decide,by decide⟩ : ℚ) (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7067_0_0v (by simp) n7067_0_0t2
private theorem n7067_0_0j3 : SpanFeatureComponent (atomOwner ⟨7067,by decide⟩) 131 (⟨7269697,11059200,by decide,by decide⟩ : ℚ) (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7067_0_0v (by simp) n7067_0_0t3
private theorem n7067_0_0j5 : SpanFeatureComponent (atomOwner ⟨7067,by decide⟩) 131 (⟨7269697,11059200,by decide,by decide⟩ : ℚ) (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7067_0_0v (by simp) n7067_0_0t5
private theorem n7067_0_0j6 : SpanFeatureComponent (atomOwner ⟨7067,by decide⟩) 131 (⟨7269697,11059200,by decide,by decide⟩ : ℚ) (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7067_0_0v (fun _ => activeSpan131) n7067_0_0t6
private theorem n7067_0_0j7 : SpanFeatureComponent (atomOwner ⟨7067,by decide⟩) 131 (⟨7269697,11059200,by decide,by decide⟩ : ℚ) (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7067_0_0v (by simp) n7067_0_0t7
private theorem n7067_0_0j8 : SpanFeatureComponent (atomOwner ⟨7067,by decide⟩) 131 (⟨7269697,11059200,by decide,by decide⟩ : ℚ) (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7067_0_0v (by simp) n7067_0_0t8
private theorem n7067_0_0j9 : SpanFeatureComponent (atomOwner ⟨7067,by decide⟩) 131 (⟨7269697,11059200,by decide,by decide⟩ : ℚ) (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7067_0_0v (by simp) n7067_0_0t9
private theorem n7067_0_0j4 : SpanFeatureComponent (atomOwner ⟨7067,by decide⟩) 131 (⟨7269697,11059200,by decide,by decide⟩ : ℚ) (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7067_valid endpointValue7068_valid endpointPass7067_4
private theorem n7067_0_0j10 : SpanFeatureComponent (atomOwner ⟨7067,by decide⟩) 131 (⟨7269697,11059200,by decide,by decide⟩ : ℚ) (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7067_valid endpointValue7068_valid endpointPass7067_10
theorem atomReplay7067 : Numerics.SpanFeatureBounds (atomOwner ⟨7067,by decide⟩) (atomSpan ⟨7067,by decide⟩) (atomLeft ⟨7067,by decide⟩) (atomRight ⟨7067,by decide⟩) := by
  have hs : atomSpan ⟨7067,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7067,by decide⟩ = (⟨7269697,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7067,by decide⟩ = (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7067_0_0j0
  · exact n7067_0_0j1
  · exact n7067_0_0j2
  · exact n7067_0_0j3
  · exact n7067_0_0j4
  · exact n7067_0_0j5
  · exact n7067_0_0j6
  · exact n7067_0_0j7
  · exact n7067_0_0j8
  · exact n7067_0_0j9
  · exact n7067_0_0j10
private theorem n7068_0_0j0 : SpanFeatureComponent (atomOwner ⟨7068,by decide⟩) 131 (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7068_0_0v (by simp) n7068_0_0t0
private theorem n7068_0_0j1 : SpanFeatureComponent (atomOwner ⟨7068,by decide⟩) 131 (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7068_0_0v (by simp) n7068_0_0t1
private theorem n7068_0_0j2 : SpanFeatureComponent (atomOwner ⟨7068,by decide⟩) 131 (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7068_0_0v (by simp) n7068_0_0t2
private theorem n7068_0_0j3 : SpanFeatureComponent (atomOwner ⟨7068,by decide⟩) 131 (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7068_0_0v (by simp) n7068_0_0t3
private theorem n7068_0_0j5 : SpanFeatureComponent (atomOwner ⟨7068,by decide⟩) 131 (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7068_0_0v (by simp) n7068_0_0t5
private theorem n7068_0_0j6 : SpanFeatureComponent (atomOwner ⟨7068,by decide⟩) 131 (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7068_0_0v (fun _ => activeSpan131) n7068_0_0t6
private theorem n7068_0_0j7 : SpanFeatureComponent (atomOwner ⟨7068,by decide⟩) 131 (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7068_0_0v (by simp) n7068_0_0t7
private theorem n7068_0_0j8 : SpanFeatureComponent (atomOwner ⟨7068,by decide⟩) 131 (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7068_0_0v (by simp) n7068_0_0t8
private theorem n7068_0_0j9 : SpanFeatureComponent (atomOwner ⟨7068,by decide⟩) 131 (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7068_0_0v (by simp) n7068_0_0t9
private theorem n7068_0_0j4 : SpanFeatureComponent (atomOwner ⟨7068,by decide⟩) 131 (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7068_valid endpointValue7069_valid endpointPass7068_4
private theorem n7068_0_0j10 : SpanFeatureComponent (atomOwner ⟨7068,by decide⟩) 131 (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7068_valid endpointValue7069_valid endpointPass7068_10
theorem atomReplay7068 : Numerics.SpanFeatureBounds (atomOwner ⟨7068,by decide⟩) (atomSpan ⟨7068,by decide⟩) (atomLeft ⟨7068,by decide⟩) (atomRight ⟨7068,by decide⟩) := by
  have hs : atomSpan ⟨7068,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7068,by decide⟩ = (⟨1102856317,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7068,by decide⟩ = (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7068_0_0j0
  · exact n7068_0_0j1
  · exact n7068_0_0j2
  · exact n7068_0_0j3
  · exact n7068_0_0j4
  · exact n7068_0_0j5
  · exact n7068_0_0j6
  · exact n7068_0_0j7
  · exact n7068_0_0j8
  · exact n7068_0_0j9
  · exact n7068_0_0j10
private theorem n7069_0_0j0 : SpanFeatureComponent (atomOwner ⟨7069,by decide⟩) 131 (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7069_0_0v (by simp) n7069_0_0t0
private theorem n7069_0_0j1 : SpanFeatureComponent (atomOwner ⟨7069,by decide⟩) 131 (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7069_0_0v (by simp) n7069_0_0t1
private theorem n7069_0_0j2 : SpanFeatureComponent (atomOwner ⟨7069,by decide⟩) 131 (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7069_0_0v (by simp) n7069_0_0t2
private theorem n7069_0_0j3 : SpanFeatureComponent (atomOwner ⟨7069,by decide⟩) 131 (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7069_0_0v (by simp) n7069_0_0t3
private theorem n7069_0_0j5 : SpanFeatureComponent (atomOwner ⟨7069,by decide⟩) 131 (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7069_0_0v (by simp) n7069_0_0t5
private theorem n7069_0_0j6 : SpanFeatureComponent (atomOwner ⟨7069,by decide⟩) 131 (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7069_0_0v (fun _ => activeSpan131) n7069_0_0t6
private theorem n7069_0_0j7 : SpanFeatureComponent (atomOwner ⟨7069,by decide⟩) 131 (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7069_0_0v (by simp) n7069_0_0t7
private theorem n7069_0_0j8 : SpanFeatureComponent (atomOwner ⟨7069,by decide⟩) 131 (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7069_0_0v (by simp) n7069_0_0t8
private theorem n7069_0_0j9 : SpanFeatureComponent (atomOwner ⟨7069,by decide⟩) 131 (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7069_0_0v (by simp) n7069_0_0t9
private theorem n7069_0_0j4 : SpanFeatureComponent (atomOwner ⟨7069,by decide⟩) 131 (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7069_valid endpointValue7070_valid endpointPass7069_4
private theorem n7069_0_0j10 : SpanFeatureComponent (atomOwner ⟨7069,by decide⟩) 131 (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7069_valid endpointValue7070_valid endpointPass7069_10
theorem atomReplay7069 : Numerics.SpanFeatureBounds (atomOwner ⟨7069,by decide⟩) (atomSpan ⟨7069,by decide⟩) (atomLeft ⟨7069,by decide⟩) (atomRight ⟨7069,by decide⟩) := by
  have hs : atomSpan ⟨7069,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7069,by decide⟩ = (⟨3722195287,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7069,by decide⟩ = (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7069_0_0j0
  · exact n7069_0_0j1
  · exact n7069_0_0j2
  · exact n7069_0_0j3
  · exact n7069_0_0j4
  · exact n7069_0_0j5
  · exact n7069_0_0j6
  · exact n7069_0_0j7
  · exact n7069_0_0j8
  · exact n7069_0_0j9
  · exact n7069_0_0j10
private theorem n7070_0_0j0 : SpanFeatureComponent (atomOwner ⟨7070,by decide⟩) 131 (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) (⟨17232897,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7070_0_0v (by simp) n7070_0_0t0
private theorem n7070_0_0j1 : SpanFeatureComponent (atomOwner ⟨7070,by decide⟩) 131 (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) (⟨17232897,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7070_0_0v (by simp) n7070_0_0t1
private theorem n7070_0_0j2 : SpanFeatureComponent (atomOwner ⟨7070,by decide⟩) 131 (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) (⟨17232897,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7070_0_0v (by simp) n7070_0_0t2
private theorem n7070_0_0j3 : SpanFeatureComponent (atomOwner ⟨7070,by decide⟩) 131 (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) (⟨17232897,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7070_0_0v (by simp) n7070_0_0t3
private theorem n7070_0_0j5 : SpanFeatureComponent (atomOwner ⟨7070,by decide⟩) 131 (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) (⟨17232897,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7070_0_0v (by simp) n7070_0_0t5
private theorem n7070_0_0j6 : SpanFeatureComponent (atomOwner ⟨7070,by decide⟩) 131 (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) (⟨17232897,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7070_0_0v (fun _ => activeSpan131) n7070_0_0t6
private theorem n7070_0_0j7 : SpanFeatureComponent (atomOwner ⟨7070,by decide⟩) 131 (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) (⟨17232897,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7070_0_0v (by simp) n7070_0_0t7
private theorem n7070_0_0j8 : SpanFeatureComponent (atomOwner ⟨7070,by decide⟩) 131 (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) (⟨17232897,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7070_0_0v (by simp) n7070_0_0t8
private theorem n7070_0_0j9 : SpanFeatureComponent (atomOwner ⟨7070,by decide⟩) 131 (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) (⟨17232897,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7070_0_0v (by simp) n7070_0_0t9
private theorem n7070_0_0j4 : SpanFeatureComponent (atomOwner ⟨7070,by decide⟩) 131 (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) (⟨17232897,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7070_valid endpointValue7071_valid endpointPass7070_4
private theorem n7070_0_0j10 : SpanFeatureComponent (atomOwner ⟨7070,by decide⟩) 131 (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) (⟨17232897,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7070_valid endpointValue7071_valid endpointPass7070_10
theorem atomReplay7070 : Numerics.SpanFeatureBounds (atomOwner ⟨7070,by decide⟩) (atomSpan ⟨7070,by decide⟩) (atomLeft ⟨7070,by decide⟩) (atomRight ⟨7070,by decide⟩) := by
  have hs : atomSpan ⟨7070,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7070,by decide⟩ = (⟨29778004117,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7070,by decide⟩ = (⟨17232897,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7070_0_0j0
  · exact n7070_0_0j1
  · exact n7070_0_0j2
  · exact n7070_0_0j3
  · exact n7070_0_0j4
  · exact n7070_0_0j5
  · exact n7070_0_0j6
  · exact n7070_0_0j7
  · exact n7070_0_0j8
  · exact n7070_0_0j9
  · exact n7070_0_0j10
private theorem n7071_0_0j0 : SpanFeatureComponent (atomOwner ⟨7071,by decide⟩) 131 (⟨17232897,26214400,by decide,by decide⟩ : ℚ) (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7071_0_0v (by simp) n7071_0_0t0
private theorem n7071_0_0j1 : SpanFeatureComponent (atomOwner ⟨7071,by decide⟩) 131 (⟨17232897,26214400,by decide,by decide⟩ : ℚ) (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7071_0_0v (by simp) n7071_0_0t1
private theorem n7071_0_0j2 : SpanFeatureComponent (atomOwner ⟨7071,by decide⟩) 131 (⟨17232897,26214400,by decide,by decide⟩ : ℚ) (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7071_0_0v (by simp) n7071_0_0t2
private theorem n7071_0_0j3 : SpanFeatureComponent (atomOwner ⟨7071,by decide⟩) 131 (⟨17232897,26214400,by decide,by decide⟩ : ℚ) (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7071_0_0v (by simp) n7071_0_0t3
private theorem n7071_0_0j5 : SpanFeatureComponent (atomOwner ⟨7071,by decide⟩) 131 (⟨17232897,26214400,by decide,by decide⟩ : ℚ) (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7071_0_0v (by simp) n7071_0_0t5
private theorem n7071_0_0j6 : SpanFeatureComponent (atomOwner ⟨7071,by decide⟩) 131 (⟨17232897,26214400,by decide,by decide⟩ : ℚ) (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7071_0_0v (fun _ => activeSpan131) n7071_0_0t6
private theorem n7071_0_0j7 : SpanFeatureComponent (atomOwner ⟨7071,by decide⟩) 131 (⟨17232897,26214400,by decide,by decide⟩ : ℚ) (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7071_0_0v (by simp) n7071_0_0t7
private theorem n7071_0_0j8 : SpanFeatureComponent (atomOwner ⟨7071,by decide⟩) 131 (⟨17232897,26214400,by decide,by decide⟩ : ℚ) (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7071_0_0v (by simp) n7071_0_0t8
private theorem n7071_0_0j9 : SpanFeatureComponent (atomOwner ⟨7071,by decide⟩) 131 (⟨17232897,26214400,by decide,by decide⟩ : ℚ) (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7071_0_0v (by simp) n7071_0_0t9
private theorem n7071_0_0j4 : SpanFeatureComponent (atomOwner ⟨7071,by decide⟩) 131 (⟨17232897,26214400,by decide,by decide⟩ : ℚ) (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7071_valid endpointValue7072_valid endpointPass7071_4
private theorem n7071_0_0j10 : SpanFeatureComponent (atomOwner ⟨7071,by decide⟩) 131 (⟨17232897,26214400,by decide,by decide⟩ : ℚ) (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7071_valid endpointValue7072_valid endpointPass7071_10
theorem atomReplay7071 : Numerics.SpanFeatureBounds (atomOwner ⟨7071,by decide⟩) (atomSpan ⟨7071,by decide⟩) (atomLeft ⟨7071,by decide⟩) (atomRight ⟨7071,by decide⟩) := by
  have hs : atomSpan ⟨7071,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7071,by decide⟩ = (⟨17232897,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7071,by decide⟩ = (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7071_0_0j0
  · exact n7071_0_0j1
  · exact n7071_0_0j2
  · exact n7071_0_0j3
  · exact n7071_0_0j4
  · exact n7071_0_0j5
  · exact n7071_0_0j6
  · exact n7071_0_0j7
  · exact n7071_0_0j8
  · exact n7071_0_0j9
  · exact n7071_0_0j10

theorem replayPart220 : CoversIndices AtomReplayed 7040 7072 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7040 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7040
  · intro h
    exact atomReplay7041
  · intro h
    exact atomReplay7042
  · intro h
    exact atomReplay7043
  · intro h
    exact atomReplay7044
  · intro h
    exact atomReplay7045
  · intro h
    exact atomReplay7046
  · intro h
    exact atomReplay7047
  · intro h
    exact atomReplay7048
  · intro h
    exact atomReplay7049
  · intro h
    exact atomReplay7050
  · intro h
    exact atomReplay7051
  · intro h
    exact atomReplay7052
  · intro h
    exact atomReplay7053
  · intro h
    exact atomReplay7054
  · intro h
    exact atomReplay7055
  · intro h
    exact atomReplay7056
  · intro h
    exact atomReplay7057
  · intro h
    exact atomReplay7058
  · intro h
    exact atomReplay7059
  · intro h
    exact atomReplay7060
  · intro h
    exact atomReplay7061
  · intro h
    exact atomReplay7062
  · intro h
    exact atomReplay7063
  · intro h
    exact atomReplay7064
  · intro h
    exact atomReplay7065
  · intro h
    exact atomReplay7066
  · intro h
    exact atomReplay7067
  · intro h
    exact atomReplay7068
  · intro h
    exact atomReplay7069
  · intro h
    exact atomReplay7070
  · intro h
    exact atomReplay7071
end Frankl.CertificateFeature
