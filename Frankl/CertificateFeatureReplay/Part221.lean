import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part221
import Frankl.CertificateFeatureReplay.Part219
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7072_0_0j0 : SpanFeatureComponent (atomOwner ⟨7072,by decide⟩) 131 (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7072_0_0v (by simp) n7072_0_0t0
private theorem n7072_0_0j1 : SpanFeatureComponent (atomOwner ⟨7072,by decide⟩) 131 (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7072_0_0v (by simp) n7072_0_0t1
private theorem n7072_0_0j2 : SpanFeatureComponent (atomOwner ⟨7072,by decide⟩) 131 (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7072_0_0v (by simp) n7072_0_0t2
private theorem n7072_0_0j3 : SpanFeatureComponent (atomOwner ⟨7072,by decide⟩) 131 (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7072_0_0v (by simp) n7072_0_0t3
private theorem n7072_0_0j5 : SpanFeatureComponent (atomOwner ⟨7072,by decide⟩) 131 (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7072_0_0v (by simp) n7072_0_0t5
private theorem n7072_0_0j6 : SpanFeatureComponent (atomOwner ⟨7072,by decide⟩) 131 (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7072_0_0v (fun _ => activeSpan131) n7072_0_0t6
private theorem n7072_0_0j7 : SpanFeatureComponent (atomOwner ⟨7072,by decide⟩) 131 (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7072_0_0v (by simp) n7072_0_0t7
private theorem n7072_0_0j8 : SpanFeatureComponent (atomOwner ⟨7072,by decide⟩) 131 (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7072_0_0v (by simp) n7072_0_0t8
private theorem n7072_0_0j9 : SpanFeatureComponent (atomOwner ⟨7072,by decide⟩) 131 (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7072_0_0v (by simp) n7072_0_0t9
private theorem n7072_0_0j4 : SpanFeatureComponent (atomOwner ⟨7072,by decide⟩) 131 (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7072_valid endpointValue7073_valid endpointPass7072_4
private theorem n7072_0_0j10 : SpanFeatureComponent (atomOwner ⟨7072,by decide⟩) 131 (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7072_valid endpointValue7073_valid endpointPass7072_10
theorem atomReplay7072 : Numerics.SpanFeatureBounds (atomOwner ⟨7072,by decide⟩) (atomSpan ⟨7072,by decide⟩) (atomLeft ⟨7072,by decide⟩) (atomRight ⟨7072,by decide⟩) := by
  have hs : atomSpan ⟨7072,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7072,by decide⟩ = (⟨29778887987,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7072,by decide⟩ = (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7072_0_0j0
  · exact n7072_0_0j1
  · exact n7072_0_0j2
  · exact n7072_0_0j3
  · exact n7072_0_0j4
  · exact n7072_0_0j5
  · exact n7072_0_0j6
  · exact n7072_0_0j7
  · exact n7072_0_0j8
  · exact n7072_0_0j9
  · exact n7072_0_0j10
private theorem n7073_0_0j0 : SpanFeatureComponent (atomOwner ⟨7073,by decide⟩) 131 (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7073_0_0v (by simp) n7073_0_0t0
private theorem n7073_0_0j1 : SpanFeatureComponent (atomOwner ⟨7073,by decide⟩) 131 (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7073_0_0v (by simp) n7073_0_0t1
private theorem n7073_0_0j2 : SpanFeatureComponent (atomOwner ⟨7073,by decide⟩) 131 (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7073_0_0v (by simp) n7073_0_0t2
private theorem n7073_0_0j3 : SpanFeatureComponent (atomOwner ⟨7073,by decide⟩) 131 (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7073_0_0v (by simp) n7073_0_0t3
private theorem n7073_0_0j5 : SpanFeatureComponent (atomOwner ⟨7073,by decide⟩) 131 (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7073_0_0v (by simp) n7073_0_0t5
private theorem n7073_0_0j6 : SpanFeatureComponent (atomOwner ⟨7073,by decide⟩) 131 (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7073_0_0v (fun _ => activeSpan131) n7073_0_0t6
private theorem n7073_0_0j7 : SpanFeatureComponent (atomOwner ⟨7073,by decide⟩) 131 (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7073_0_0v (by simp) n7073_0_0t7
private theorem n7073_0_0j8 : SpanFeatureComponent (atomOwner ⟨7073,by decide⟩) 131 (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7073_0_0v (by simp) n7073_0_0t8
private theorem n7073_0_0j9 : SpanFeatureComponent (atomOwner ⟨7073,by decide⟩) 131 (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7073_0_0v (by simp) n7073_0_0t9
private theorem n7073_0_0j4 : SpanFeatureComponent (atomOwner ⟨7073,by decide⟩) 131 (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7073_valid endpointValue7074_valid endpointPass7073_4
private theorem n7073_0_0j10 : SpanFeatureComponent (atomOwner ⟨7073,by decide⟩) 131 (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7073_valid endpointValue7074_valid endpointPass7073_10
theorem atomReplay7073 : Numerics.SpanFeatureBounds (atomOwner ⟨7073,by decide⟩) (atomSpan ⟨7073,by decide⟩) (atomLeft ⟨7073,by decide⟩) (atomRight ⟨7073,by decide⟩) := by
  have hs : atomSpan ⟨7073,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7073,by decide⟩ = (⟨3722416253,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7073,by decide⟩ = (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7073_0_0j0
  · exact n7073_0_0j1
  · exact n7073_0_0j2
  · exact n7073_0_0j3
  · exact n7073_0_0j4
  · exact n7073_0_0j5
  · exact n7073_0_0j6
  · exact n7073_0_0j7
  · exact n7073_0_0j8
  · exact n7073_0_0j9
  · exact n7073_0_0j10
private theorem n7074_0_0j0 : SpanFeatureComponent (atomOwner ⟨7074,by decide⟩) 131 (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) (⟨58164481,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7074_0_0v (by simp) n7074_0_0t0
private theorem n7074_0_0j1 : SpanFeatureComponent (atomOwner ⟨7074,by decide⟩) 131 (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) (⟨58164481,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7074_0_0v (by simp) n7074_0_0t1
private theorem n7074_0_0j2 : SpanFeatureComponent (atomOwner ⟨7074,by decide⟩) 131 (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) (⟨58164481,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7074_0_0v (by simp) n7074_0_0t2
private theorem n7074_0_0j3 : SpanFeatureComponent (atomOwner ⟨7074,by decide⟩) 131 (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) (⟨58164481,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7074_0_0v (by simp) n7074_0_0t3
private theorem n7074_0_0j5 : SpanFeatureComponent (atomOwner ⟨7074,by decide⟩) 131 (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) (⟨58164481,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7074_0_0v (by simp) n7074_0_0t5
private theorem n7074_0_0j6 : SpanFeatureComponent (atomOwner ⟨7074,by decide⟩) 131 (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) (⟨58164481,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7074_0_0v (fun _ => activeSpan131) n7074_0_0t6
private theorem n7074_0_0j7 : SpanFeatureComponent (atomOwner ⟨7074,by decide⟩) 131 (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) (⟨58164481,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7074_0_0v (by simp) n7074_0_0t7
private theorem n7074_0_0j8 : SpanFeatureComponent (atomOwner ⟨7074,by decide⟩) 131 (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) (⟨58164481,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7074_0_0v (by simp) n7074_0_0t8
private theorem n7074_0_0j9 : SpanFeatureComponent (atomOwner ⟨7074,by decide⟩) 131 (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) (⟨58164481,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7074_0_0v (by simp) n7074_0_0t9
private theorem n7074_0_0j4 : SpanFeatureComponent (atomOwner ⟨7074,by decide⟩) 131 (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) (⟨58164481,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7074_valid endpointValue7075_valid endpointPass7074_4
private theorem n7074_0_0j10 : SpanFeatureComponent (atomOwner ⟨7074,by decide⟩) 131 (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) (⟨58164481,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7074_valid endpointValue7075_valid endpointPass7074_10
theorem atomReplay7074 : Numerics.SpanFeatureBounds (atomOwner ⟨7074,by decide⟩) (atomSpan ⟨7074,by decide⟩) (atomLeft ⟨7074,by decide⟩) (atomRight ⟨7074,by decide⟩) := by
  have hs : atomSpan ⟨7074,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7074,by decide⟩ = (⟨1102954523,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7074,by decide⟩ = (⟨58164481,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7074_0_0j0
  · exact n7074_0_0j1
  · exact n7074_0_0j2
  · exact n7074_0_0j3
  · exact n7074_0_0j4
  · exact n7074_0_0j5
  · exact n7074_0_0j6
  · exact n7074_0_0j7
  · exact n7074_0_0j8
  · exact n7074_0_0j9
  · exact n7074_0_0j10
private theorem n7075_0_0j0 : SpanFeatureComponent (atomOwner ⟨7075,by decide⟩) 131 (⟨58164481,88473600,by decide,by decide⟩ : ℚ) (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7075_0_0v (by simp) n7075_0_0t0
private theorem n7075_0_0j1 : SpanFeatureComponent (atomOwner ⟨7075,by decide⟩) 131 (⟨58164481,88473600,by decide,by decide⟩ : ℚ) (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7075_0_0v (by simp) n7075_0_0t1
private theorem n7075_0_0j2 : SpanFeatureComponent (atomOwner ⟨7075,by decide⟩) 131 (⟨58164481,88473600,by decide,by decide⟩ : ℚ) (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7075_0_0v (by simp) n7075_0_0t2
private theorem n7075_0_0j3 : SpanFeatureComponent (atomOwner ⟨7075,by decide⟩) 131 (⟨58164481,88473600,by decide,by decide⟩ : ℚ) (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7075_0_0v (by simp) n7075_0_0t3
private theorem n7075_0_0j5 : SpanFeatureComponent (atomOwner ⟨7075,by decide⟩) 131 (⟨58164481,88473600,by decide,by decide⟩ : ℚ) (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7075_0_0v (by simp) n7075_0_0t5
private theorem n7075_0_0j6 : SpanFeatureComponent (atomOwner ⟨7075,by decide⟩) 131 (⟨58164481,88473600,by decide,by decide⟩ : ℚ) (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7075_0_0v (fun _ => activeSpan131) n7075_0_0t6
private theorem n7075_0_0j7 : SpanFeatureComponent (atomOwner ⟨7075,by decide⟩) 131 (⟨58164481,88473600,by decide,by decide⟩ : ℚ) (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7075_0_0v (by simp) n7075_0_0t7
private theorem n7075_0_0j8 : SpanFeatureComponent (atomOwner ⟨7075,by decide⟩) 131 (⟨58164481,88473600,by decide,by decide⟩ : ℚ) (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7075_0_0v (by simp) n7075_0_0t8
private theorem n7075_0_0j9 : SpanFeatureComponent (atomOwner ⟨7075,by decide⟩) 131 (⟨58164481,88473600,by decide,by decide⟩ : ℚ) (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7075_0_0v (by simp) n7075_0_0t9
private theorem n7075_0_0j4 : SpanFeatureComponent (atomOwner ⟨7075,by decide⟩) 131 (⟨58164481,88473600,by decide,by decide⟩ : ℚ) (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7075_valid endpointValue7076_valid endpointPass7075_4
private theorem n7075_0_0j10 : SpanFeatureComponent (atomOwner ⟨7075,by decide⟩) 131 (⟨58164481,88473600,by decide,by decide⟩ : ℚ) (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7075_valid endpointValue7076_valid endpointPass7075_10
theorem atomReplay7075 : Numerics.SpanFeatureBounds (atomOwner ⟨7075,by decide⟩) (atomSpan ⟨7075,by decide⟩) (atomLeft ⟨7075,by decide⟩) (atomRight ⟨7075,by decide⟩) := by
  have hs : atomSpan ⟨7075,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7075,by decide⟩ = (⟨58164481,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7075,by decide⟩ = (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7075_0_0j0
  · exact n7075_0_0j1
  · exact n7075_0_0j2
  · exact n7075_0_0j3
  · exact n7075_0_0j4
  · exact n7075_0_0j5
  · exact n7075_0_0j6
  · exact n7075_0_0j7
  · exact n7075_0_0j8
  · exact n7075_0_0j9
  · exact n7075_0_0j10
private theorem n7076_0_0j0 : SpanFeatureComponent (atomOwner ⟨7076,by decide⟩) 131 (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) (⟨137875457,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7076_0_0v (by simp) n7076_0_0t0
private theorem n7076_0_0j1 : SpanFeatureComponent (atomOwner ⟨7076,by decide⟩) 131 (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) (⟨137875457,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7076_0_0v (by simp) n7076_0_0t1
private theorem n7076_0_0j2 : SpanFeatureComponent (atomOwner ⟨7076,by decide⟩) 131 (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) (⟨137875457,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7076_0_0v (by simp) n7076_0_0t2
private theorem n7076_0_0j3 : SpanFeatureComponent (atomOwner ⟨7076,by decide⟩) 131 (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) (⟨137875457,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7076_0_0v (by simp) n7076_0_0t3
private theorem n7076_0_0j5 : SpanFeatureComponent (atomOwner ⟨7076,by decide⟩) 131 (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) (⟨137875457,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7076_0_0v (by simp) n7076_0_0t5
private theorem n7076_0_0j6 : SpanFeatureComponent (atomOwner ⟨7076,by decide⟩) 131 (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) (⟨137875457,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7076_0_0v (fun _ => activeSpan131) n7076_0_0t6
private theorem n7076_0_0j7 : SpanFeatureComponent (atomOwner ⟨7076,by decide⟩) 131 (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) (⟨137875457,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7076_0_0v (by simp) n7076_0_0t7
private theorem n7076_0_0j8 : SpanFeatureComponent (atomOwner ⟨7076,by decide⟩) 131 (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) (⟨137875457,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7076_0_0v (by simp) n7076_0_0t8
private theorem n7076_0_0j9 : SpanFeatureComponent (atomOwner ⟨7076,by decide⟩) 131 (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) (⟨137875457,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7076_0_0v (by simp) n7076_0_0t9
private theorem n7076_0_0j4 : SpanFeatureComponent (atomOwner ⟨7076,by decide⟩) 131 (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) (⟨137875457,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7076_valid endpointValue7077_valid endpointPass7076_4
private theorem n7076_0_0j10 : SpanFeatureComponent (atomOwner ⟨7076,by decide⟩) 131 (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) (⟨137875457,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7076_valid endpointValue7077_valid endpointPass7076_10
theorem atomReplay7076 : Numerics.SpanFeatureBounds (atomOwner ⟨7076,by decide⟩) (atomSpan ⟨7076,by decide⟩) (atomLeft ⟨7076,by decide⟩) (atomRight ⟨7076,by decide⟩) := by
  have hs : atomSpan ⟨7076,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7076,by decide⟩ = (⟨29780656471,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7076,by decide⟩ = (⟨137875457,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7076_0_0j0
  · exact n7076_0_0j1
  · exact n7076_0_0j2
  · exact n7076_0_0j3
  · exact n7076_0_0j4
  · exact n7076_0_0j5
  · exact n7076_0_0j6
  · exact n7076_0_0j7
  · exact n7076_0_0j8
  · exact n7076_0_0j9
  · exact n7076_0_0j10
private theorem n7077_0_0j0 : SpanFeatureComponent (atomOwner ⟨7077,by decide⟩) 131 (⟨137875457,209715200,by decide,by decide⟩ : ℚ) (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7077_0_0v (by simp) n7077_0_0t0
private theorem n7077_0_0j1 : SpanFeatureComponent (atomOwner ⟨7077,by decide⟩) 131 (⟨137875457,209715200,by decide,by decide⟩ : ℚ) (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7077_0_0v (by simp) n7077_0_0t1
private theorem n7077_0_0j2 : SpanFeatureComponent (atomOwner ⟨7077,by decide⟩) 131 (⟨137875457,209715200,by decide,by decide⟩ : ℚ) (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7077_0_0v (by simp) n7077_0_0t2
private theorem n7077_0_0j3 : SpanFeatureComponent (atomOwner ⟨7077,by decide⟩) 131 (⟨137875457,209715200,by decide,by decide⟩ : ℚ) (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7077_0_0v (by simp) n7077_0_0t3
private theorem n7077_0_0j5 : SpanFeatureComponent (atomOwner ⟨7077,by decide⟩) 131 (⟨137875457,209715200,by decide,by decide⟩ : ℚ) (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7077_0_0v (by simp) n7077_0_0t5
private theorem n7077_0_0j6 : SpanFeatureComponent (atomOwner ⟨7077,by decide⟩) 131 (⟨137875457,209715200,by decide,by decide⟩ : ℚ) (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7077_0_0v (fun _ => activeSpan131) n7077_0_0t6
private theorem n7077_0_0j7 : SpanFeatureComponent (atomOwner ⟨7077,by decide⟩) 131 (⟨137875457,209715200,by decide,by decide⟩ : ℚ) (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7077_0_0v (by simp) n7077_0_0t7
private theorem n7077_0_0j8 : SpanFeatureComponent (atomOwner ⟨7077,by decide⟩) 131 (⟨137875457,209715200,by decide,by decide⟩ : ℚ) (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7077_0_0v (by simp) n7077_0_0t8
private theorem n7077_0_0j9 : SpanFeatureComponent (atomOwner ⟨7077,by decide⟩) 131 (⟨137875457,209715200,by decide,by decide⟩ : ℚ) (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7077_0_0v (by simp) n7077_0_0t9
private theorem n7077_0_0j4 : SpanFeatureComponent (atomOwner ⟨7077,by decide⟩) 131 (⟨137875457,209715200,by decide,by decide⟩ : ℚ) (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7077_valid endpointValue7078_valid endpointPass7077_4
private theorem n7077_0_0j10 : SpanFeatureComponent (atomOwner ⟨7077,by decide⟩) 131 (⟨137875457,209715200,by decide,by decide⟩ : ℚ) (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7077_valid endpointValue7078_valid endpointPass7077_10
theorem atomReplay7077 : Numerics.SpanFeatureBounds (atomOwner ⟨7077,by decide⟩) (atomSpan ⟨7077,by decide⟩) (atomLeft ⟨7077,by decide⟩) (atomRight ⟨7077,by decide⟩) := by
  have hs : atomSpan ⟨7077,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7077,by decide⟩ = (⟨137875457,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7077,by decide⟩ = (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7077_0_0j0
  · exact n7077_0_0j1
  · exact n7077_0_0j2
  · exact n7077_0_0j3
  · exact n7077_0_0j4
  · exact n7077_0_0j5
  · exact n7077_0_0j6
  · exact n7077_0_0j7
  · exact n7077_0_0j8
  · exact n7077_0_0j9
  · exact n7077_0_0j10
private theorem n7078_0_0j0 : SpanFeatureComponent (atomOwner ⟨7078,by decide⟩) 131 (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) (⟨465343489,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7078_0_0v (by simp) n7078_0_0t0
private theorem n7078_0_0j1 : SpanFeatureComponent (atomOwner ⟨7078,by decide⟩) 131 (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) (⟨465343489,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7078_0_0v (by simp) n7078_0_0t1
private theorem n7078_0_0j2 : SpanFeatureComponent (atomOwner ⟨7078,by decide⟩) 131 (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) (⟨465343489,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7078_0_0v (by simp) n7078_0_0t2
private theorem n7078_0_0j3 : SpanFeatureComponent (atomOwner ⟨7078,by decide⟩) 131 (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) (⟨465343489,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7078_0_0v (by simp) n7078_0_0t3
private theorem n7078_0_0j5 : SpanFeatureComponent (atomOwner ⟨7078,by decide⟩) 131 (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) (⟨465343489,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7078_0_0v (by simp) n7078_0_0t5
private theorem n7078_0_0j6 : SpanFeatureComponent (atomOwner ⟨7078,by decide⟩) 131 (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) (⟨465343489,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7078_0_0v (fun _ => activeSpan131) n7078_0_0t6
private theorem n7078_0_0j7 : SpanFeatureComponent (atomOwner ⟨7078,by decide⟩) 131 (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) (⟨465343489,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7078_0_0v (by simp) n7078_0_0t7
private theorem n7078_0_0j8 : SpanFeatureComponent (atomOwner ⟨7078,by decide⟩) 131 (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) (⟨465343489,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7078_0_0v (by simp) n7078_0_0t8
private theorem n7078_0_0j9 : SpanFeatureComponent (atomOwner ⟨7078,by decide⟩) 131 (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) (⟨465343489,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7078_0_0v (by simp) n7078_0_0t9
private theorem n7078_0_0j4 : SpanFeatureComponent (atomOwner ⟨7078,by decide⟩) 131 (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) (⟨465343489,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7078_valid endpointValue7079_valid endpointPass7078_4
private theorem n7078_0_0j10 : SpanFeatureComponent (atomOwner ⟨7078,by decide⟩) 131 (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) (⟨465343489,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7078_valid endpointValue7079_valid endpointPass7078_10
theorem atomReplay7078 : Numerics.SpanFeatureBounds (atomOwner ⟨7078,by decide⟩) (atomSpan ⟨7078,by decide⟩) (atomLeft ⟨7078,by decide⟩) (atomRight ⟨7078,by decide⟩) := by
  have hs : atomSpan ⟨7078,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7078,by decide⟩ = (⟨29781540989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7078,by decide⟩ = (⟨465343489,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7078_0_0j0
  · exact n7078_0_0j1
  · exact n7078_0_0j2
  · exact n7078_0_0j3
  · exact n7078_0_0j4
  · exact n7078_0_0j5
  · exact n7078_0_0j6
  · exact n7078_0_0j7
  · exact n7078_0_0j8
  · exact n7078_0_0j9
  · exact n7078_0_0j10
private theorem n7079_0_0j0 : SpanFeatureComponent (atomOwner ⟨7079,by decide⟩) 131 (⟨465343489,707788800,by decide,by decide⟩ : ℚ) (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7079_0_0v (by simp) n7079_0_0t0
private theorem n7079_0_0j1 : SpanFeatureComponent (atomOwner ⟨7079,by decide⟩) 131 (⟨465343489,707788800,by decide,by decide⟩ : ℚ) (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7079_0_0v (by simp) n7079_0_0t1
private theorem n7079_0_0j2 : SpanFeatureComponent (atomOwner ⟨7079,by decide⟩) 131 (⟨465343489,707788800,by decide,by decide⟩ : ℚ) (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7079_0_0v (by simp) n7079_0_0t2
private theorem n7079_0_0j3 : SpanFeatureComponent (atomOwner ⟨7079,by decide⟩) 131 (⟨465343489,707788800,by decide,by decide⟩ : ℚ) (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7079_0_0v (by simp) n7079_0_0t3
private theorem n7079_0_0j5 : SpanFeatureComponent (atomOwner ⟨7079,by decide⟩) 131 (⟨465343489,707788800,by decide,by decide⟩ : ℚ) (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7079_0_0v (by simp) n7079_0_0t5
private theorem n7079_0_0j6 : SpanFeatureComponent (atomOwner ⟨7079,by decide⟩) 131 (⟨465343489,707788800,by decide,by decide⟩ : ℚ) (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7079_0_0v (fun _ => activeSpan131) n7079_0_0t6
private theorem n7079_0_0j7 : SpanFeatureComponent (atomOwner ⟨7079,by decide⟩) 131 (⟨465343489,707788800,by decide,by decide⟩ : ℚ) (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7079_0_0v (by simp) n7079_0_0t7
private theorem n7079_0_0j8 : SpanFeatureComponent (atomOwner ⟨7079,by decide⟩) 131 (⟨465343489,707788800,by decide,by decide⟩ : ℚ) (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7079_0_0v (by simp) n7079_0_0t8
private theorem n7079_0_0j9 : SpanFeatureComponent (atomOwner ⟨7079,by decide⟩) 131 (⟨465343489,707788800,by decide,by decide⟩ : ℚ) (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7079_0_0v (by simp) n7079_0_0t9
private theorem n7079_0_0j4 : SpanFeatureComponent (atomOwner ⟨7079,by decide⟩) 131 (⟨465343489,707788800,by decide,by decide⟩ : ℚ) (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7079_valid endpointValue7080_valid endpointPass7079_4
private theorem n7079_0_0j10 : SpanFeatureComponent (atomOwner ⟨7079,by decide⟩) 131 (⟨465343489,707788800,by decide,by decide⟩ : ℚ) (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7079_valid endpointValue7080_valid endpointPass7079_10
theorem atomReplay7079 : Numerics.SpanFeatureBounds (atomOwner ⟨7079,by decide⟩) (atomSpan ⟨7079,by decide⟩) (atomLeft ⟨7079,by decide⟩) (atomRight ⟨7079,by decide⟩) := by
  have hs : atomSpan ⟨7079,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7079,by decide⟩ = (⟨465343489,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7079,by decide⟩ = (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7079_0_0j0
  · exact n7079_0_0j1
  · exact n7079_0_0j2
  · exact n7079_0_0j3
  · exact n7079_0_0j4
  · exact n7079_0_0j5
  · exact n7079_0_0j6
  · exact n7079_0_0j7
  · exact n7079_0_0j8
  · exact n7079_0_0j9
  · exact n7079_0_0j10
private theorem n7080_0_0j0 : SpanFeatureComponent (atomOwner ⟨7080,by decide⟩) 131 (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7080_0_0v (by simp) n7080_0_0t0
private theorem n7080_0_0j1 : SpanFeatureComponent (atomOwner ⟨7080,by decide⟩) 131 (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7080_0_0v (by simp) n7080_0_0t1
private theorem n7080_0_0j2 : SpanFeatureComponent (atomOwner ⟨7080,by decide⟩) 131 (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7080_0_0v (by simp) n7080_0_0t2
private theorem n7080_0_0j3 : SpanFeatureComponent (atomOwner ⟨7080,by decide⟩) 131 (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7080_0_0v (by simp) n7080_0_0t3
private theorem n7080_0_0j5 : SpanFeatureComponent (atomOwner ⟨7080,by decide⟩) 131 (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7080_0_0v (by simp) n7080_0_0t5
private theorem n7080_0_0j6 : SpanFeatureComponent (atomOwner ⟨7080,by decide⟩) 131 (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7080_0_0v (fun _ => activeSpan131) n7080_0_0t6
private theorem n7080_0_0j7 : SpanFeatureComponent (atomOwner ⟨7080,by decide⟩) 131 (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7080_0_0v (by simp) n7080_0_0t7
private theorem n7080_0_0j8 : SpanFeatureComponent (atomOwner ⟨7080,by decide⟩) 131 (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7080_0_0v (by simp) n7080_0_0t8
private theorem n7080_0_0j9 : SpanFeatureComponent (atomOwner ⟨7080,by decide⟩) 131 (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7080_0_0v (by simp) n7080_0_0t9
private theorem n7080_0_0j4 : SpanFeatureComponent (atomOwner ⟨7080,by decide⟩) 131 (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7080_valid endpointValue7081_valid endpointPass7080_4
private theorem n7080_0_0j10 : SpanFeatureComponent (atomOwner ⟨7080,by decide⟩) 131 (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7080_valid endpointValue7081_valid endpointPass7080_10
theorem atomReplay7080 : Numerics.SpanFeatureBounds (atomOwner ⟨7080,by decide⟩) (atomSpan ⟨7080,by decide⟩) (atomLeft ⟨7080,by decide⟩) (atomRight ⟨7080,by decide⟩) := by
  have hs : atomSpan ⟨7080,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7080,by decide⟩ = (⟨1103052801,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7080,by decide⟩ = (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7080_0_0j0
  · exact n7080_0_0j1
  · exact n7080_0_0j2
  · exact n7080_0_0j3
  · exact n7080_0_0j4
  · exact n7080_0_0j5
  · exact n7080_0_0j6
  · exact n7080_0_0j7
  · exact n7080_0_0j8
  · exact n7080_0_0j9
  · exact n7080_0_0j10
private theorem n7081_0_0j0 : SpanFeatureComponent (atomOwner ⟨7081,by decide⟩) 131 (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7081_0_0v (by simp) n7081_0_0t0
private theorem n7081_0_0j1 : SpanFeatureComponent (atomOwner ⟨7081,by decide⟩) 131 (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7081_0_0v (by simp) n7081_0_0t1
private theorem n7081_0_0j2 : SpanFeatureComponent (atomOwner ⟨7081,by decide⟩) 131 (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7081_0_0v (by simp) n7081_0_0t2
private theorem n7081_0_0j3 : SpanFeatureComponent (atomOwner ⟨7081,by decide⟩) 131 (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7081_0_0v (by simp) n7081_0_0t3
private theorem n7081_0_0j5 : SpanFeatureComponent (atomOwner ⟨7081,by decide⟩) 131 (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7081_0_0v (by simp) n7081_0_0t5
private theorem n7081_0_0j6 : SpanFeatureComponent (atomOwner ⟨7081,by decide⟩) 131 (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7081_0_0v (fun _ => activeSpan131) n7081_0_0t6
private theorem n7081_0_0j7 : SpanFeatureComponent (atomOwner ⟨7081,by decide⟩) 131 (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7081_0_0v (by simp) n7081_0_0t7
private theorem n7081_0_0j8 : SpanFeatureComponent (atomOwner ⟨7081,by decide⟩) 131 (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7081_0_0v (by simp) n7081_0_0t8
private theorem n7081_0_0j9 : SpanFeatureComponent (atomOwner ⟨7081,by decide⟩) 131 (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7081_0_0v (by simp) n7081_0_0t9
private theorem n7081_0_0j4 : SpanFeatureComponent (atomOwner ⟨7081,by decide⟩) 131 (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7081_valid endpointValue7082_valid endpointPass7081_4
private theorem n7081_0_0j10 : SpanFeatureComponent (atomOwner ⟨7081,by decide⟩) 131 (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7081_valid endpointValue7082_valid endpointPass7081_10
theorem atomReplay7081 : Numerics.SpanFeatureBounds (atomOwner ⟨7081,by decide⟩) (atomSpan ⟨7081,by decide⟩) (atomLeft ⟨7081,by decide⟩) (atomRight ⟨7081,by decide⟩) := by
  have hs : atomSpan ⟨7081,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7081,by decide⟩ = (⟨3722858497,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7081,by decide⟩ = (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7081_0_0j0
  · exact n7081_0_0j1
  · exact n7081_0_0j2
  · exact n7081_0_0j3
  · exact n7081_0_0j4
  · exact n7081_0_0j5
  · exact n7081_0_0j6
  · exact n7081_0_0j7
  · exact n7081_0_0j8
  · exact n7081_0_0j9
  · exact n7081_0_0j10
private theorem n7082_0_0j0 : SpanFeatureComponent (atomOwner ⟨7082,by decide⟩) 131 (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) (⟨263,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7082_0_0v (by simp) n7082_0_0t0
private theorem n7082_0_0j1 : SpanFeatureComponent (atomOwner ⟨7082,by decide⟩) 131 (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) (⟨263,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7082_0_0v (by simp) n7082_0_0t1
private theorem n7082_0_0j2 : SpanFeatureComponent (atomOwner ⟨7082,by decide⟩) 131 (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) (⟨263,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7082_0_0v (by simp) n7082_0_0t2
private theorem n7082_0_0j3 : SpanFeatureComponent (atomOwner ⟨7082,by decide⟩) 131 (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) (⟨263,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7082_0_0v (by simp) n7082_0_0t3
private theorem n7082_0_0j5 : SpanFeatureComponent (atomOwner ⟨7082,by decide⟩) 131 (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) (⟨263,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7082_0_0v (by simp) n7082_0_0t5
private theorem n7082_0_0j6 : SpanFeatureComponent (atomOwner ⟨7082,by decide⟩) 131 (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) (⟨263,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7082_0_0v (fun _ => activeSpan131) n7082_0_0t6
private theorem n7082_0_0j7 : SpanFeatureComponent (atomOwner ⟨7082,by decide⟩) 131 (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) (⟨263,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7082_0_0v (by simp) n7082_0_0t7
private theorem n7082_0_0j8 : SpanFeatureComponent (atomOwner ⟨7082,by decide⟩) 131 (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) (⟨263,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7082_0_0v (by simp) n7082_0_0t8
private theorem n7082_0_0j9 : SpanFeatureComponent (atomOwner ⟨7082,by decide⟩) 131 (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) (⟨263,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7082_0_0v (by simp) n7082_0_0t9
private theorem n7082_0_0j4 : SpanFeatureComponent (atomOwner ⟨7082,by decide⟩) 131 (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) (⟨263,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7082_valid endpointValue7083_valid endpointPass7082_4
private theorem n7082_0_0j10 : SpanFeatureComponent (atomOwner ⟨7082,by decide⟩) 131 (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) (⟨263,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7082_valid endpointValue7083_valid endpointPass7082_10
theorem atomReplay7082 : Numerics.SpanFeatureBounds (atomOwner ⟨7082,by decide⟩) (atomSpan ⟨7082,by decide⟩) (atomLeft ⟨7082,by decide⟩) (atomRight ⟨7082,by decide⟩) := by
  have hs : atomSpan ⟨7082,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7082,by decide⟩ = (⟨29783310337,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7082,by decide⟩ = (⟨263,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7082_0_0j0
  · exact n7082_0_0j1
  · exact n7082_0_0j2
  · exact n7082_0_0j3
  · exact n7082_0_0j4
  · exact n7082_0_0j5
  · exact n7082_0_0j6
  · exact n7082_0_0j7
  · exact n7082_0_0j8
  · exact n7082_0_0j9
  · exact n7082_0_0j10
private theorem n7083_0_0j0 : SpanFeatureComponent (atomOwner ⟨7083,by decide⟩) 131 (⟨263,400,by decide,by decide⟩ : ℚ) (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7083_0_0v (by simp) n7083_0_0t0
private theorem n7083_0_0j1 : SpanFeatureComponent (atomOwner ⟨7083,by decide⟩) 131 (⟨263,400,by decide,by decide⟩ : ℚ) (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7083_0_0v (by simp) n7083_0_0t1
private theorem n7083_0_0j2 : SpanFeatureComponent (atomOwner ⟨7083,by decide⟩) 131 (⟨263,400,by decide,by decide⟩ : ℚ) (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7083_0_0v (by simp) n7083_0_0t2
private theorem n7083_0_0j3 : SpanFeatureComponent (atomOwner ⟨7083,by decide⟩) 131 (⟨263,400,by decide,by decide⟩ : ℚ) (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7083_0_0v (by simp) n7083_0_0t3
private theorem n7083_0_0j5 : SpanFeatureComponent (atomOwner ⟨7083,by decide⟩) 131 (⟨263,400,by decide,by decide⟩ : ℚ) (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7083_0_0v (by simp) n7083_0_0t5
private theorem n7083_0_0j6 : SpanFeatureComponent (atomOwner ⟨7083,by decide⟩) 131 (⟨263,400,by decide,by decide⟩ : ℚ) (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7083_0_0v (fun _ => activeSpan131) n7083_0_0t6
private theorem n7083_0_0j7 : SpanFeatureComponent (atomOwner ⟨7083,by decide⟩) 131 (⟨263,400,by decide,by decide⟩ : ℚ) (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7083_0_0v (by simp) n7083_0_0t7
private theorem n7083_0_0j8 : SpanFeatureComponent (atomOwner ⟨7083,by decide⟩) 131 (⟨263,400,by decide,by decide⟩ : ℚ) (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7083_0_0v (by simp) n7083_0_0t8
private theorem n7083_0_0j9 : SpanFeatureComponent (atomOwner ⟨7083,by decide⟩) 131 (⟨263,400,by decide,by decide⟩ : ℚ) (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7083_0_0v (by simp) n7083_0_0t9
private theorem n7083_0_0j4 : SpanFeatureComponent (atomOwner ⟨7083,by decide⟩) 131 (⟨263,400,by decide,by decide⟩ : ℚ) (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7083_valid endpointValue7084_valid endpointPass7083_4
private theorem n7083_0_0j10 : SpanFeatureComponent (atomOwner ⟨7083,by decide⟩) 131 (⟨263,400,by decide,by decide⟩ : ℚ) (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7083_valid endpointValue7084_valid endpointPass7083_10
theorem atomReplay7083 : Numerics.SpanFeatureBounds (atomOwner ⟨7083,by decide⟩) (atomSpan ⟨7083,by decide⟩) (atomLeft ⟨7083,by decide⟩) (atomRight ⟨7083,by decide⟩) := by
  have hs : atomSpan ⟨7083,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7083,by decide⟩ = (⟨263,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7083,by decide⟩ = (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7083_0_0j0
  · exact n7083_0_0j1
  · exact n7083_0_0j2
  · exact n7083_0_0j3
  · exact n7083_0_0j4
  · exact n7083_0_0j5
  · exact n7083_0_0j6
  · exact n7083_0_0j7
  · exact n7083_0_0j8
  · exact n7083_0_0j9
  · exact n7083_0_0j10
private theorem n7084_0_0j0 : SpanFeatureComponent (atomOwner ⟨7084,by decide⟩) 131 (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7084_0_0v (by simp) n7084_0_0t0
private theorem n7084_0_0j1 : SpanFeatureComponent (atomOwner ⟨7084,by decide⟩) 131 (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7084_0_0v (by simp) n7084_0_0t1
private theorem n7084_0_0j2 : SpanFeatureComponent (atomOwner ⟨7084,by decide⟩) 131 (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7084_0_0v (by simp) n7084_0_0t2
private theorem n7084_0_0j3 : SpanFeatureComponent (atomOwner ⟨7084,by decide⟩) 131 (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7084_0_0v (by simp) n7084_0_0t3
private theorem n7084_0_0j5 : SpanFeatureComponent (atomOwner ⟨7084,by decide⟩) 131 (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7084_0_0v (by simp) n7084_0_0t5
private theorem n7084_0_0j6 : SpanFeatureComponent (atomOwner ⟨7084,by decide⟩) 131 (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7084_0_0v (fun _ => activeSpan131) n7084_0_0t6
private theorem n7084_0_0j7 : SpanFeatureComponent (atomOwner ⟨7084,by decide⟩) 131 (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7084_0_0v (by simp) n7084_0_0t7
private theorem n7084_0_0j8 : SpanFeatureComponent (atomOwner ⟨7084,by decide⟩) 131 (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7084_0_0v (by simp) n7084_0_0t8
private theorem n7084_0_0j9 : SpanFeatureComponent (atomOwner ⟨7084,by decide⟩) 131 (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7084_0_0v (by simp) n7084_0_0t9
private theorem n7084_0_0j4 : SpanFeatureComponent (atomOwner ⟨7084,by decide⟩) 131 (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7084_valid endpointValue7085_valid endpointPass7084_4
private theorem n7084_0_0j10 : SpanFeatureComponent (atomOwner ⟨7084,by decide⟩) 131 (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7084_valid endpointValue7085_valid endpointPass7084_10
theorem atomReplay7084 : Numerics.SpanFeatureBounds (atomOwner ⟨7084,by decide⟩) (atomSpan ⟨7084,by decide⟩) (atomLeft ⟨7084,by decide⟩) (atomRight ⟨7084,by decide⟩) := by
  have hs : atomSpan ⟨7084,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7084,by decide⟩ = (⟨29784195071,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7084,by decide⟩ = (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7084_0_0j0
  · exact n7084_0_0j1
  · exact n7084_0_0j2
  · exact n7084_0_0j3
  · exact n7084_0_0j4
  · exact n7084_0_0j5
  · exact n7084_0_0j6
  · exact n7084_0_0j7
  · exact n7084_0_0j8
  · exact n7084_0_0j9
  · exact n7084_0_0j10
private theorem n7085_0_0j0 : SpanFeatureComponent (atomOwner ⟨7085,by decide⟩) 131 (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7085_0_0v (by simp) n7085_0_0t0
private theorem n7085_0_0j1 : SpanFeatureComponent (atomOwner ⟨7085,by decide⟩) 131 (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7085_0_0v (by simp) n7085_0_0t1
private theorem n7085_0_0j2 : SpanFeatureComponent (atomOwner ⟨7085,by decide⟩) 131 (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7085_0_0v (by simp) n7085_0_0t2
private theorem n7085_0_0j3 : SpanFeatureComponent (atomOwner ⟨7085,by decide⟩) 131 (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7085_0_0v (by simp) n7085_0_0t3
private theorem n7085_0_0j5 : SpanFeatureComponent (atomOwner ⟨7085,by decide⟩) 131 (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7085_0_0v (by simp) n7085_0_0t5
private theorem n7085_0_0j6 : SpanFeatureComponent (atomOwner ⟨7085,by decide⟩) 131 (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7085_0_0v (fun _ => activeSpan131) n7085_0_0t6
private theorem n7085_0_0j7 : SpanFeatureComponent (atomOwner ⟨7085,by decide⟩) 131 (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7085_0_0v (by simp) n7085_0_0t7
private theorem n7085_0_0j8 : SpanFeatureComponent (atomOwner ⟨7085,by decide⟩) 131 (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7085_0_0v (by simp) n7085_0_0t8
private theorem n7085_0_0j9 : SpanFeatureComponent (atomOwner ⟨7085,by decide⟩) 131 (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7085_0_0v (by simp) n7085_0_0t9
private theorem n7085_0_0j4 : SpanFeatureComponent (atomOwner ⟨7085,by decide⟩) 131 (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7085_valid endpointValue7086_valid endpointPass7085_4
private theorem n7085_0_0j10 : SpanFeatureComponent (atomOwner ⟨7085,by decide⟩) 131 (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7085_valid endpointValue7086_valid endpointPass7085_10
theorem atomReplay7085 : Numerics.SpanFeatureBounds (atomOwner ⟨7085,by decide⟩) (atomSpan ⟨7085,by decide⟩) (atomLeft ⟨7085,by decide⟩) (atomRight ⟨7085,by decide⟩) := by
  have hs : atomSpan ⟨7085,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7085,by decide⟩ = (⟨3723079679,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7085,by decide⟩ = (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7085_0_0j0
  · exact n7085_0_0j1
  · exact n7085_0_0j2
  · exact n7085_0_0j3
  · exact n7085_0_0j4
  · exact n7085_0_0j5
  · exact n7085_0_0j6
  · exact n7085_0_0j7
  · exact n7085_0_0j8
  · exact n7085_0_0j9
  · exact n7085_0_0j10
private theorem n7086_0_0j0 : SpanFeatureComponent (atomOwner ⟨7086,by decide⟩) 131 (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) (⟨465398783,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7086_0_0v (by simp) n7086_0_0t0
private theorem n7086_0_0j1 : SpanFeatureComponent (atomOwner ⟨7086,by decide⟩) 131 (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) (⟨465398783,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7086_0_0v (by simp) n7086_0_0t1
private theorem n7086_0_0j2 : SpanFeatureComponent (atomOwner ⟨7086,by decide⟩) 131 (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) (⟨465398783,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7086_0_0v (by simp) n7086_0_0t2
private theorem n7086_0_0j3 : SpanFeatureComponent (atomOwner ⟨7086,by decide⟩) 131 (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) (⟨465398783,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7086_0_0v (by simp) n7086_0_0t3
private theorem n7086_0_0j5 : SpanFeatureComponent (atomOwner ⟨7086,by decide⟩) 131 (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) (⟨465398783,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7086_0_0v (by simp) n7086_0_0t5
private theorem n7086_0_0j6 : SpanFeatureComponent (atomOwner ⟨7086,by decide⟩) 131 (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) (⟨465398783,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7086_0_0v (fun _ => activeSpan131) n7086_0_0t6
private theorem n7086_0_0j7 : SpanFeatureComponent (atomOwner ⟨7086,by decide⟩) 131 (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) (⟨465398783,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7086_0_0v (by simp) n7086_0_0t7
private theorem n7086_0_0j8 : SpanFeatureComponent (atomOwner ⟨7086,by decide⟩) 131 (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) (⟨465398783,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7086_0_0v (by simp) n7086_0_0t8
private theorem n7086_0_0j9 : SpanFeatureComponent (atomOwner ⟨7086,by decide⟩) 131 (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) (⟨465398783,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7086_0_0v (by simp) n7086_0_0t9
private theorem n7086_0_0j4 : SpanFeatureComponent (atomOwner ⟨7086,by decide⟩) 131 (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) (⟨465398783,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7086_valid endpointValue7087_valid endpointPass7086_4
private theorem n7086_0_0j10 : SpanFeatureComponent (atomOwner ⟨7086,by decide⟩) 131 (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) (⟨465398783,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7086_valid endpointValue7087_valid endpointPass7086_10
theorem atomReplay7086 : Numerics.SpanFeatureBounds (atomOwner ⟨7086,by decide⟩) (atomSpan ⟨7086,by decide⟩) (atomLeft ⟨7086,by decide⟩) (atomRight ⟨7086,by decide⟩) := by
  have hs : atomSpan ⟨7086,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7086,by decide⟩ = (⟨1103151103,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7086,by decide⟩ = (⟨465398783,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7086_0_0j0
  · exact n7086_0_0j1
  · exact n7086_0_0j2
  · exact n7086_0_0j3
  · exact n7086_0_0j4
  · exact n7086_0_0j5
  · exact n7086_0_0j6
  · exact n7086_0_0j7
  · exact n7086_0_0j8
  · exact n7086_0_0j9
  · exact n7086_0_0j10
private theorem n7087_0_0j0 : SpanFeatureComponent (atomOwner ⟨7087,by decide⟩) 131 (⟨465398783,707788800,by decide,by decide⟩ : ℚ) (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7087_0_0v (by simp) n7087_0_0t0
private theorem n7087_0_0j1 : SpanFeatureComponent (atomOwner ⟨7087,by decide⟩) 131 (⟨465398783,707788800,by decide,by decide⟩ : ℚ) (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7087_0_0v (by simp) n7087_0_0t1
private theorem n7087_0_0j2 : SpanFeatureComponent (atomOwner ⟨7087,by decide⟩) 131 (⟨465398783,707788800,by decide,by decide⟩ : ℚ) (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7087_0_0v (by simp) n7087_0_0t2
private theorem n7087_0_0j3 : SpanFeatureComponent (atomOwner ⟨7087,by decide⟩) 131 (⟨465398783,707788800,by decide,by decide⟩ : ℚ) (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7087_0_0v (by simp) n7087_0_0t3
private theorem n7087_0_0j5 : SpanFeatureComponent (atomOwner ⟨7087,by decide⟩) 131 (⟨465398783,707788800,by decide,by decide⟩ : ℚ) (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7087_0_0v (by simp) n7087_0_0t5
private theorem n7087_0_0j6 : SpanFeatureComponent (atomOwner ⟨7087,by decide⟩) 131 (⟨465398783,707788800,by decide,by decide⟩ : ℚ) (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7087_0_0v (fun _ => activeSpan131) n7087_0_0t6
private theorem n7087_0_0j7 : SpanFeatureComponent (atomOwner ⟨7087,by decide⟩) 131 (⟨465398783,707788800,by decide,by decide⟩ : ℚ) (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7087_0_0v (by simp) n7087_0_0t7
private theorem n7087_0_0j8 : SpanFeatureComponent (atomOwner ⟨7087,by decide⟩) 131 (⟨465398783,707788800,by decide,by decide⟩ : ℚ) (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7087_0_0v (by simp) n7087_0_0t8
private theorem n7087_0_0j9 : SpanFeatureComponent (atomOwner ⟨7087,by decide⟩) 131 (⟨465398783,707788800,by decide,by decide⟩ : ℚ) (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7087_0_0v (by simp) n7087_0_0t9
private theorem n7087_0_0j4 : SpanFeatureComponent (atomOwner ⟨7087,by decide⟩) 131 (⟨465398783,707788800,by decide,by decide⟩ : ℚ) (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7087_valid endpointValue7088_valid endpointPass7087_4
private theorem n7087_0_0j10 : SpanFeatureComponent (atomOwner ⟨7087,by decide⟩) 131 (⟨465398783,707788800,by decide,by decide⟩ : ℚ) (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7087_valid endpointValue7088_valid endpointPass7087_10
theorem atomReplay7087 : Numerics.SpanFeatureBounds (atomOwner ⟨7087,by decide⟩) (atomSpan ⟨7087,by decide⟩) (atomLeft ⟨7087,by decide⟩) (atomRight ⟨7087,by decide⟩) := by
  have hs : atomSpan ⟨7087,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7087,by decide⟩ = (⟨465398783,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7087,by decide⟩ = (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7087_0_0j0
  · exact n7087_0_0j1
  · exact n7087_0_0j2
  · exact n7087_0_0j3
  · exact n7087_0_0j4
  · exact n7087_0_0j5
  · exact n7087_0_0j6
  · exact n7087_0_0j7
  · exact n7087_0_0j8
  · exact n7087_0_0j9
  · exact n7087_0_0j10
private theorem n7088_0_0j0 : SpanFeatureComponent (atomOwner ⟨7088,by decide⟩) 131 (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) (⟨137900031,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7088_0_0v (by simp) n7088_0_0t0
private theorem n7088_0_0j1 : SpanFeatureComponent (atomOwner ⟨7088,by decide⟩) 131 (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) (⟨137900031,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7088_0_0v (by simp) n7088_0_0t1
private theorem n7088_0_0j2 : SpanFeatureComponent (atomOwner ⟨7088,by decide⟩) 131 (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) (⟨137900031,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7088_0_0v (by simp) n7088_0_0t2
private theorem n7088_0_0j3 : SpanFeatureComponent (atomOwner ⟨7088,by decide⟩) 131 (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) (⟨137900031,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7088_0_0v (by simp) n7088_0_0t3
private theorem n7088_0_0j5 : SpanFeatureComponent (atomOwner ⟨7088,by decide⟩) 131 (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) (⟨137900031,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7088_0_0v (by simp) n7088_0_0t5
private theorem n7088_0_0j6 : SpanFeatureComponent (atomOwner ⟨7088,by decide⟩) 131 (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) (⟨137900031,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7088_0_0v (fun _ => activeSpan131) n7088_0_0t6
private theorem n7088_0_0j7 : SpanFeatureComponent (atomOwner ⟨7088,by decide⟩) 131 (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) (⟨137900031,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7088_0_0v (by simp) n7088_0_0t7
private theorem n7088_0_0j8 : SpanFeatureComponent (atomOwner ⟨7088,by decide⟩) 131 (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) (⟨137900031,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7088_0_0v (by simp) n7088_0_0t8
private theorem n7088_0_0j9 : SpanFeatureComponent (atomOwner ⟨7088,by decide⟩) 131 (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) (⟨137900031,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7088_0_0v (by simp) n7088_0_0t9
private theorem n7088_0_0j4 : SpanFeatureComponent (atomOwner ⟨7088,by decide⟩) 131 (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) (⟨137900031,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7088_valid endpointValue7089_valid endpointPass7088_4
private theorem n7088_0_0j10 : SpanFeatureComponent (atomOwner ⟨7088,by decide⟩) 131 (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) (⟨137900031,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7088_valid endpointValue7089_valid endpointPass7088_10
theorem atomReplay7088 : Numerics.SpanFeatureBounds (atomOwner ⟨7088,by decide⟩) (atomSpan ⟨7088,by decide⟩) (atomLeft ⟨7088,by decide⟩) (atomRight ⟨7088,by decide⟩) := by
  have hs : atomSpan ⟨7088,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7088,by decide⟩ = (⟨29785964419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7088,by decide⟩ = (⟨137900031,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7088_0_0j0
  · exact n7088_0_0j1
  · exact n7088_0_0j2
  · exact n7088_0_0j3
  · exact n7088_0_0j4
  · exact n7088_0_0j5
  · exact n7088_0_0j6
  · exact n7088_0_0j7
  · exact n7088_0_0j8
  · exact n7088_0_0j9
  · exact n7088_0_0j10
private theorem n7089_0_0j0 : SpanFeatureComponent (atomOwner ⟨7089,by decide⟩) 131 (⟨137900031,209715200,by decide,by decide⟩ : ℚ) (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7089_0_0v (by simp) n7089_0_0t0
private theorem n7089_0_0j1 : SpanFeatureComponent (atomOwner ⟨7089,by decide⟩) 131 (⟨137900031,209715200,by decide,by decide⟩ : ℚ) (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7089_0_0v (by simp) n7089_0_0t1
private theorem n7089_0_0j2 : SpanFeatureComponent (atomOwner ⟨7089,by decide⟩) 131 (⟨137900031,209715200,by decide,by decide⟩ : ℚ) (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7089_0_0v (by simp) n7089_0_0t2
private theorem n7089_0_0j3 : SpanFeatureComponent (atomOwner ⟨7089,by decide⟩) 131 (⟨137900031,209715200,by decide,by decide⟩ : ℚ) (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7089_0_0v (by simp) n7089_0_0t3
private theorem n7089_0_0j5 : SpanFeatureComponent (atomOwner ⟨7089,by decide⟩) 131 (⟨137900031,209715200,by decide,by decide⟩ : ℚ) (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7089_0_0v (by simp) n7089_0_0t5
private theorem n7089_0_0j6 : SpanFeatureComponent (atomOwner ⟨7089,by decide⟩) 131 (⟨137900031,209715200,by decide,by decide⟩ : ℚ) (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7089_0_0v (fun _ => activeSpan131) n7089_0_0t6
private theorem n7089_0_0j7 : SpanFeatureComponent (atomOwner ⟨7089,by decide⟩) 131 (⟨137900031,209715200,by decide,by decide⟩ : ℚ) (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7089_0_0v (by simp) n7089_0_0t7
private theorem n7089_0_0j8 : SpanFeatureComponent (atomOwner ⟨7089,by decide⟩) 131 (⟨137900031,209715200,by decide,by decide⟩ : ℚ) (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7089_0_0v (by simp) n7089_0_0t8
private theorem n7089_0_0j9 : SpanFeatureComponent (atomOwner ⟨7089,by decide⟩) 131 (⟨137900031,209715200,by decide,by decide⟩ : ℚ) (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7089_0_0v (by simp) n7089_0_0t9
private theorem n7089_0_0j4 : SpanFeatureComponent (atomOwner ⟨7089,by decide⟩) 131 (⟨137900031,209715200,by decide,by decide⟩ : ℚ) (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7089_valid endpointValue7090_valid endpointPass7089_4
private theorem n7089_0_0j10 : SpanFeatureComponent (atomOwner ⟨7089,by decide⟩) 131 (⟨137900031,209715200,by decide,by decide⟩ : ℚ) (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7089_valid endpointValue7090_valid endpointPass7089_10
theorem atomReplay7089 : Numerics.SpanFeatureBounds (atomOwner ⟨7089,by decide⟩) (atomSpan ⟨7089,by decide⟩) (atomLeft ⟨7089,by decide⟩) (atomRight ⟨7089,by decide⟩) := by
  have hs : atomSpan ⟨7089,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7089,by decide⟩ = (⟨137900031,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7089,by decide⟩ = (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7089_0_0j0
  · exact n7089_0_0j1
  · exact n7089_0_0j2
  · exact n7089_0_0j3
  · exact n7089_0_0j4
  · exact n7089_0_0j5
  · exact n7089_0_0j6
  · exact n7089_0_0j7
  · exact n7089_0_0j8
  · exact n7089_0_0j9
  · exact n7089_0_0j10
private theorem n7090_0_0j0 : SpanFeatureComponent (atomOwner ⟨7090,by decide⟩) 131 (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) (⟨58178303,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7090_0_0v (by simp) n7090_0_0t0
private theorem n7090_0_0j1 : SpanFeatureComponent (atomOwner ⟨7090,by decide⟩) 131 (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) (⟨58178303,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7090_0_0v (by simp) n7090_0_0t1
private theorem n7090_0_0j2 : SpanFeatureComponent (atomOwner ⟨7090,by decide⟩) 131 (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) (⟨58178303,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7090_0_0v (by simp) n7090_0_0t2
private theorem n7090_0_0j3 : SpanFeatureComponent (atomOwner ⟨7090,by decide⟩) 131 (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) (⟨58178303,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7090_0_0v (by simp) n7090_0_0t3
private theorem n7090_0_0j5 : SpanFeatureComponent (atomOwner ⟨7090,by decide⟩) 131 (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) (⟨58178303,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7090_0_0v (by simp) n7090_0_0t5
private theorem n7090_0_0j6 : SpanFeatureComponent (atomOwner ⟨7090,by decide⟩) 131 (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) (⟨58178303,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7090_0_0v (fun _ => activeSpan131) n7090_0_0t6
private theorem n7090_0_0j7 : SpanFeatureComponent (atomOwner ⟨7090,by decide⟩) 131 (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) (⟨58178303,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7090_0_0v (by simp) n7090_0_0t7
private theorem n7090_0_0j8 : SpanFeatureComponent (atomOwner ⟨7090,by decide⟩) 131 (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) (⟨58178303,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7090_0_0v (by simp) n7090_0_0t8
private theorem n7090_0_0j9 : SpanFeatureComponent (atomOwner ⟨7090,by decide⟩) 131 (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) (⟨58178303,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7090_0_0v (by simp) n7090_0_0t9
private theorem n7090_0_0j4 : SpanFeatureComponent (atomOwner ⟨7090,by decide⟩) 131 (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) (⟨58178303,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7090_valid endpointValue7091_valid endpointPass7090_4
private theorem n7090_0_0j10 : SpanFeatureComponent (atomOwner ⟨7090,by decide⟩) 131 (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) (⟨58178303,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7090_valid endpointValue7091_valid endpointPass7090_10
theorem atomReplay7090 : Numerics.SpanFeatureBounds (atomOwner ⟨7090,by decide⟩) (atomSpan ⟨7090,by decide⟩) (atomLeft ⟨7090,by decide⟩) (atomRight ⟨7090,by decide⟩) := by
  have hs : atomSpan ⟨7090,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7090,by decide⟩ = (⟨29786848937,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7090,by decide⟩ = (⟨58178303,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7090_0_0j0
  · exact n7090_0_0j1
  · exact n7090_0_0j2
  · exact n7090_0_0j3
  · exact n7090_0_0j4
  · exact n7090_0_0j5
  · exact n7090_0_0j6
  · exact n7090_0_0j7
  · exact n7090_0_0j8
  · exact n7090_0_0j9
  · exact n7090_0_0j10
private theorem n7091_0_0j0 : SpanFeatureComponent (atomOwner ⟨7091,by decide⟩) 131 (⟨58178303,88473600,by decide,by decide⟩ : ℚ) (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7091_0_0v (by simp) n7091_0_0t0
private theorem n7091_0_0j1 : SpanFeatureComponent (atomOwner ⟨7091,by decide⟩) 131 (⟨58178303,88473600,by decide,by decide⟩ : ℚ) (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7091_0_0v (by simp) n7091_0_0t1
private theorem n7091_0_0j2 : SpanFeatureComponent (atomOwner ⟨7091,by decide⟩) 131 (⟨58178303,88473600,by decide,by decide⟩ : ℚ) (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7091_0_0v (by simp) n7091_0_0t2
private theorem n7091_0_0j3 : SpanFeatureComponent (atomOwner ⟨7091,by decide⟩) 131 (⟨58178303,88473600,by decide,by decide⟩ : ℚ) (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7091_0_0v (by simp) n7091_0_0t3
private theorem n7091_0_0j5 : SpanFeatureComponent (atomOwner ⟨7091,by decide⟩) 131 (⟨58178303,88473600,by decide,by decide⟩ : ℚ) (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7091_0_0v (by simp) n7091_0_0t5
private theorem n7091_0_0j6 : SpanFeatureComponent (atomOwner ⟨7091,by decide⟩) 131 (⟨58178303,88473600,by decide,by decide⟩ : ℚ) (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7091_0_0v (fun _ => activeSpan131) n7091_0_0t6
private theorem n7091_0_0j7 : SpanFeatureComponent (atomOwner ⟨7091,by decide⟩) 131 (⟨58178303,88473600,by decide,by decide⟩ : ℚ) (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7091_0_0v (by simp) n7091_0_0t7
private theorem n7091_0_0j8 : SpanFeatureComponent (atomOwner ⟨7091,by decide⟩) 131 (⟨58178303,88473600,by decide,by decide⟩ : ℚ) (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7091_0_0v (by simp) n7091_0_0t8
private theorem n7091_0_0j9 : SpanFeatureComponent (atomOwner ⟨7091,by decide⟩) 131 (⟨58178303,88473600,by decide,by decide⟩ : ℚ) (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7091_0_0v (by simp) n7091_0_0t9
private theorem n7091_0_0j4 : SpanFeatureComponent (atomOwner ⟨7091,by decide⟩) 131 (⟨58178303,88473600,by decide,by decide⟩ : ℚ) (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7091_valid endpointValue7092_valid endpointPass7091_4
private theorem n7091_0_0j10 : SpanFeatureComponent (atomOwner ⟨7091,by decide⟩) 131 (⟨58178303,88473600,by decide,by decide⟩ : ℚ) (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7091_valid endpointValue7092_valid endpointPass7091_10
theorem atomReplay7091 : Numerics.SpanFeatureBounds (atomOwner ⟨7091,by decide⟩) (atomSpan ⟨7091,by decide⟩) (atomLeft ⟨7091,by decide⟩) (atomRight ⟨7091,by decide⟩) := by
  have hs : atomSpan ⟨7091,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7091,by decide⟩ = (⟨58178303,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7091,by decide⟩ = (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7091_0_0j0
  · exact n7091_0_0j1
  · exact n7091_0_0j2
  · exact n7091_0_0j3
  · exact n7091_0_0j4
  · exact n7091_0_0j5
  · exact n7091_0_0j6
  · exact n7091_0_0j7
  · exact n7091_0_0j8
  · exact n7091_0_0j9
  · exact n7091_0_0j10
private theorem n7092_0_0j0 : SpanFeatureComponent (atomOwner ⟨7092,by decide⟩) 131 (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7092_0_0v (by simp) n7092_0_0t0
private theorem n7092_0_0j1 : SpanFeatureComponent (atomOwner ⟨7092,by decide⟩) 131 (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7092_0_0v (by simp) n7092_0_0t1
private theorem n7092_0_0j2 : SpanFeatureComponent (atomOwner ⟨7092,by decide⟩) 131 (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7092_0_0v (by simp) n7092_0_0t2
private theorem n7092_0_0j3 : SpanFeatureComponent (atomOwner ⟨7092,by decide⟩) 131 (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7092_0_0v (by simp) n7092_0_0t3
private theorem n7092_0_0j5 : SpanFeatureComponent (atomOwner ⟨7092,by decide⟩) 131 (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7092_0_0v (by simp) n7092_0_0t5
private theorem n7092_0_0j6 : SpanFeatureComponent (atomOwner ⟨7092,by decide⟩) 131 (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7092_0_0v (fun _ => activeSpan131) n7092_0_0t6
private theorem n7092_0_0j7 : SpanFeatureComponent (atomOwner ⟨7092,by decide⟩) 131 (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7092_0_0v (by simp) n7092_0_0t7
private theorem n7092_0_0j8 : SpanFeatureComponent (atomOwner ⟨7092,by decide⟩) 131 (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7092_0_0v (by simp) n7092_0_0t8
private theorem n7092_0_0j9 : SpanFeatureComponent (atomOwner ⟨7092,by decide⟩) 131 (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7092_0_0v (by simp) n7092_0_0t9
private theorem n7092_0_0j4 : SpanFeatureComponent (atomOwner ⟨7092,by decide⟩) 131 (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7092_valid endpointValue7093_valid endpointPass7092_4
private theorem n7092_0_0j10 : SpanFeatureComponent (atomOwner ⟨7092,by decide⟩) 131 (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7092_valid endpointValue7093_valid endpointPass7092_10
theorem atomReplay7092 : Numerics.SpanFeatureBounds (atomOwner ⟨7092,by decide⟩) (atomSpan ⟨7092,by decide⟩) (atomLeft ⟨7092,by decide⟩) (atomRight ⟨7092,by decide⟩) := by
  have hs : atomSpan ⟨7092,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7092,by decide⟩ = (⟨1103249381,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7092,by decide⟩ = (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7092_0_0j0
  · exact n7092_0_0j1
  · exact n7092_0_0j2
  · exact n7092_0_0j3
  · exact n7092_0_0j4
  · exact n7092_0_0j5
  · exact n7092_0_0j6
  · exact n7092_0_0j7
  · exact n7092_0_0j8
  · exact n7092_0_0j9
  · exact n7092_0_0j10
private theorem n7093_0_0j0 : SpanFeatureComponent (atomOwner ⟨7093,by decide⟩) 131 (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7093_0_0v (by simp) n7093_0_0t0
private theorem n7093_0_0j1 : SpanFeatureComponent (atomOwner ⟨7093,by decide⟩) 131 (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7093_0_0v (by simp) n7093_0_0t1
private theorem n7093_0_0j2 : SpanFeatureComponent (atomOwner ⟨7093,by decide⟩) 131 (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7093_0_0v (by simp) n7093_0_0t2
private theorem n7093_0_0j3 : SpanFeatureComponent (atomOwner ⟨7093,by decide⟩) 131 (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7093_0_0v (by simp) n7093_0_0t3
private theorem n7093_0_0j5 : SpanFeatureComponent (atomOwner ⟨7093,by decide⟩) 131 (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7093_0_0v (by simp) n7093_0_0t5
private theorem n7093_0_0j6 : SpanFeatureComponent (atomOwner ⟨7093,by decide⟩) 131 (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7093_0_0v (fun _ => activeSpan131) n7093_0_0t6
private theorem n7093_0_0j7 : SpanFeatureComponent (atomOwner ⟨7093,by decide⟩) 131 (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7093_0_0v (by simp) n7093_0_0t7
private theorem n7093_0_0j8 : SpanFeatureComponent (atomOwner ⟨7093,by decide⟩) 131 (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7093_0_0v (by simp) n7093_0_0t8
private theorem n7093_0_0j9 : SpanFeatureComponent (atomOwner ⟨7093,by decide⟩) 131 (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7093_0_0v (by simp) n7093_0_0t9
private theorem n7093_0_0j4 : SpanFeatureComponent (atomOwner ⟨7093,by decide⟩) 131 (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7093_valid endpointValue7094_valid endpointPass7093_4
private theorem n7093_0_0j10 : SpanFeatureComponent (atomOwner ⟨7093,by decide⟩) 131 (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7093_valid endpointValue7094_valid endpointPass7093_10
theorem atomReplay7093 : Numerics.SpanFeatureBounds (atomOwner ⟨7093,by decide⟩) (atomSpan ⟨7093,by decide⟩) (atomLeft ⟨7093,by decide⟩) (atomRight ⟨7093,by decide⟩) := by
  have hs : atomSpan ⟨7093,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7093,by decide⟩ = (⟨3723521923,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7093,by decide⟩ = (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7093_0_0j0
  · exact n7093_0_0j1
  · exact n7093_0_0j2
  · exact n7093_0_0j3
  · exact n7093_0_0j4
  · exact n7093_0_0j5
  · exact n7093_0_0j6
  · exact n7093_0_0j7
  · exact n7093_0_0j8
  · exact n7093_0_0j9
  · exact n7093_0_0j10
private theorem n7094_0_0j0 : SpanFeatureComponent (atomOwner ⟨7094,by decide⟩) 131 (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) (⟨17239039,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7094_0_0v (by simp) n7094_0_0t0
private theorem n7094_0_0j1 : SpanFeatureComponent (atomOwner ⟨7094,by decide⟩) 131 (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) (⟨17239039,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7094_0_0v (by simp) n7094_0_0t1
private theorem n7094_0_0j2 : SpanFeatureComponent (atomOwner ⟨7094,by decide⟩) 131 (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) (⟨17239039,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7094_0_0v (by simp) n7094_0_0t2
private theorem n7094_0_0j3 : SpanFeatureComponent (atomOwner ⟨7094,by decide⟩) 131 (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) (⟨17239039,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7094_0_0v (by simp) n7094_0_0t3
private theorem n7094_0_0j5 : SpanFeatureComponent (atomOwner ⟨7094,by decide⟩) 131 (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) (⟨17239039,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7094_0_0v (by simp) n7094_0_0t5
private theorem n7094_0_0j6 : SpanFeatureComponent (atomOwner ⟨7094,by decide⟩) 131 (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) (⟨17239039,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7094_0_0v (fun _ => activeSpan131) n7094_0_0t6
private theorem n7094_0_0j7 : SpanFeatureComponent (atomOwner ⟨7094,by decide⟩) 131 (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) (⟨17239039,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7094_0_0v (by simp) n7094_0_0t7
private theorem n7094_0_0j8 : SpanFeatureComponent (atomOwner ⟨7094,by decide⟩) 131 (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) (⟨17239039,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7094_0_0v (by simp) n7094_0_0t8
private theorem n7094_0_0j9 : SpanFeatureComponent (atomOwner ⟨7094,by decide⟩) 131 (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) (⟨17239039,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7094_0_0v (by simp) n7094_0_0t9
private theorem n7094_0_0j4 : SpanFeatureComponent (atomOwner ⟨7094,by decide⟩) 131 (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) (⟨17239039,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7094_valid endpointValue7095_valid endpointPass7094_4
private theorem n7094_0_0j10 : SpanFeatureComponent (atomOwner ⟨7094,by decide⟩) 131 (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) (⟨17239039,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7094_valid endpointValue7095_valid endpointPass7094_10
theorem atomReplay7094 : Numerics.SpanFeatureBounds (atomOwner ⟨7094,by decide⟩) (atomSpan ⟨7094,by decide⟩) (atomLeft ⟨7094,by decide⟩) (atomRight ⟨7094,by decide⟩) := by
  have hs : atomSpan ⟨7094,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7094,by decide⟩ = (⟨29788617421,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7094,by decide⟩ = (⟨17239039,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7094_0_0j0
  · exact n7094_0_0j1
  · exact n7094_0_0j2
  · exact n7094_0_0j3
  · exact n7094_0_0j4
  · exact n7094_0_0j5
  · exact n7094_0_0j6
  · exact n7094_0_0j7
  · exact n7094_0_0j8
  · exact n7094_0_0j9
  · exact n7094_0_0j10
private theorem n7095_0_0j0 : SpanFeatureComponent (atomOwner ⟨7095,by decide⟩) 131 (⟨17239039,26214400,by decide,by decide⟩ : ℚ) (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7095_0_0v (by simp) n7095_0_0t0
private theorem n7095_0_0j1 : SpanFeatureComponent (atomOwner ⟨7095,by decide⟩) 131 (⟨17239039,26214400,by decide,by decide⟩ : ℚ) (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7095_0_0v (by simp) n7095_0_0t1
private theorem n7095_0_0j2 : SpanFeatureComponent (atomOwner ⟨7095,by decide⟩) 131 (⟨17239039,26214400,by decide,by decide⟩ : ℚ) (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7095_0_0v (by simp) n7095_0_0t2
private theorem n7095_0_0j3 : SpanFeatureComponent (atomOwner ⟨7095,by decide⟩) 131 (⟨17239039,26214400,by decide,by decide⟩ : ℚ) (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7095_0_0v (by simp) n7095_0_0t3
private theorem n7095_0_0j5 : SpanFeatureComponent (atomOwner ⟨7095,by decide⟩) 131 (⟨17239039,26214400,by decide,by decide⟩ : ℚ) (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7095_0_0v (by simp) n7095_0_0t5
private theorem n7095_0_0j6 : SpanFeatureComponent (atomOwner ⟨7095,by decide⟩) 131 (⟨17239039,26214400,by decide,by decide⟩ : ℚ) (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7095_0_0v (fun _ => activeSpan131) n7095_0_0t6
private theorem n7095_0_0j7 : SpanFeatureComponent (atomOwner ⟨7095,by decide⟩) 131 (⟨17239039,26214400,by decide,by decide⟩ : ℚ) (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7095_0_0v (by simp) n7095_0_0t7
private theorem n7095_0_0j8 : SpanFeatureComponent (atomOwner ⟨7095,by decide⟩) 131 (⟨17239039,26214400,by decide,by decide⟩ : ℚ) (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7095_0_0v (by simp) n7095_0_0t8
private theorem n7095_0_0j9 : SpanFeatureComponent (atomOwner ⟨7095,by decide⟩) 131 (⟨17239039,26214400,by decide,by decide⟩ : ℚ) (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7095_0_0v (by simp) n7095_0_0t9
private theorem n7095_0_0j4 : SpanFeatureComponent (atomOwner ⟨7095,by decide⟩) 131 (⟨17239039,26214400,by decide,by decide⟩ : ℚ) (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7095_valid endpointValue7096_valid endpointPass7095_4
private theorem n7095_0_0j10 : SpanFeatureComponent (atomOwner ⟨7095,by decide⟩) 131 (⟨17239039,26214400,by decide,by decide⟩ : ℚ) (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7095_valid endpointValue7096_valid endpointPass7095_10
theorem atomReplay7095 : Numerics.SpanFeatureBounds (atomOwner ⟨7095,by decide⟩) (atomSpan ⟨7095,by decide⟩) (atomLeft ⟨7095,by decide⟩) (atomRight ⟨7095,by decide⟩) := by
  have hs : atomSpan ⟨7095,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7095,by decide⟩ = (⟨17239039,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7095,by decide⟩ = (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7095_0_0j0
  · exact n7095_0_0j1
  · exact n7095_0_0j2
  · exact n7095_0_0j3
  · exact n7095_0_0j4
  · exact n7095_0_0j5
  · exact n7095_0_0j6
  · exact n7095_0_0j7
  · exact n7095_0_0j8
  · exact n7095_0_0j9
  · exact n7095_0_0j10
private theorem n7096_0_0j0 : SpanFeatureComponent (atomOwner ⟨7096,by decide⟩) 131 (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7096_0_0v (by simp) n7096_0_0t0
private theorem n7096_0_0j1 : SpanFeatureComponent (atomOwner ⟨7096,by decide⟩) 131 (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7096_0_0v (by simp) n7096_0_0t1
private theorem n7096_0_0j2 : SpanFeatureComponent (atomOwner ⟨7096,by decide⟩) 131 (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7096_0_0v (by simp) n7096_0_0t2
private theorem n7096_0_0j3 : SpanFeatureComponent (atomOwner ⟨7096,by decide⟩) 131 (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7096_0_0v (by simp) n7096_0_0t3
private theorem n7096_0_0j5 : SpanFeatureComponent (atomOwner ⟨7096,by decide⟩) 131 (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7096_0_0v (by simp) n7096_0_0t5
private theorem n7096_0_0j6 : SpanFeatureComponent (atomOwner ⟨7096,by decide⟩) 131 (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7096_0_0v (fun _ => activeSpan131) n7096_0_0t6
private theorem n7096_0_0j7 : SpanFeatureComponent (atomOwner ⟨7096,by decide⟩) 131 (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7096_0_0v (by simp) n7096_0_0t7
private theorem n7096_0_0j8 : SpanFeatureComponent (atomOwner ⟨7096,by decide⟩) 131 (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7096_0_0v (by simp) n7096_0_0t8
private theorem n7096_0_0j9 : SpanFeatureComponent (atomOwner ⟨7096,by decide⟩) 131 (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7096_0_0v (by simp) n7096_0_0t9
private theorem n7096_0_0j4 : SpanFeatureComponent (atomOwner ⟨7096,by decide⟩) 131 (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7096_valid endpointValue7097_valid endpointPass7096_4
private theorem n7096_0_0j10 : SpanFeatureComponent (atomOwner ⟨7096,by decide⟩) 131 (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7096_valid endpointValue7097_valid endpointPass7096_10
theorem atomReplay7096 : Numerics.SpanFeatureBounds (atomOwner ⟨7096,by decide⟩) (atomSpan ⟨7096,by decide⟩) (atomLeft ⟨7096,by decide⟩) (atomRight ⟨7096,by decide⟩) := by
  have hs : atomSpan ⟨7096,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7096,by decide⟩ = (⟨29789501291,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7096,by decide⟩ = (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7096_0_0j0
  · exact n7096_0_0j1
  · exact n7096_0_0j2
  · exact n7096_0_0j3
  · exact n7096_0_0j4
  · exact n7096_0_0j5
  · exact n7096_0_0j6
  · exact n7096_0_0j7
  · exact n7096_0_0j8
  · exact n7096_0_0j9
  · exact n7096_0_0j10
private theorem n7097_0_0j0 : SpanFeatureComponent (atomOwner ⟨7097,by decide⟩) 131 (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7097_0_0v (by simp) n7097_0_0t0
private theorem n7097_0_0j1 : SpanFeatureComponent (atomOwner ⟨7097,by decide⟩) 131 (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7097_0_0v (by simp) n7097_0_0t1
private theorem n7097_0_0j2 : SpanFeatureComponent (atomOwner ⟨7097,by decide⟩) 131 (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7097_0_0v (by simp) n7097_0_0t2
private theorem n7097_0_0j3 : SpanFeatureComponent (atomOwner ⟨7097,by decide⟩) 131 (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7097_0_0v (by simp) n7097_0_0t3
private theorem n7097_0_0j5 : SpanFeatureComponent (atomOwner ⟨7097,by decide⟩) 131 (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7097_0_0v (by simp) n7097_0_0t5
private theorem n7097_0_0j6 : SpanFeatureComponent (atomOwner ⟨7097,by decide⟩) 131 (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7097_0_0v (fun _ => activeSpan131) n7097_0_0t6
private theorem n7097_0_0j7 : SpanFeatureComponent (atomOwner ⟨7097,by decide⟩) 131 (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7097_0_0v (by simp) n7097_0_0t7
private theorem n7097_0_0j8 : SpanFeatureComponent (atomOwner ⟨7097,by decide⟩) 131 (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7097_0_0v (by simp) n7097_0_0t8
private theorem n7097_0_0j9 : SpanFeatureComponent (atomOwner ⟨7097,by decide⟩) 131 (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7097_0_0v (by simp) n7097_0_0t9
private theorem n7097_0_0j4 : SpanFeatureComponent (atomOwner ⟨7097,by decide⟩) 131 (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7097_valid endpointValue7098_valid endpointPass7097_4
private theorem n7097_0_0j10 : SpanFeatureComponent (atomOwner ⟨7097,by decide⟩) 131 (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7097_valid endpointValue7098_valid endpointPass7097_10
theorem atomReplay7097 : Numerics.SpanFeatureBounds (atomOwner ⟨7097,by decide⟩) (atomSpan ⟨7097,by decide⟩) (atomLeft ⟨7097,by decide⟩) (atomRight ⟨7097,by decide⟩) := by
  have hs : atomSpan ⟨7097,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7097,by decide⟩ = (⟨3723742889,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7097,by decide⟩ = (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7097_0_0j0
  · exact n7097_0_0j1
  · exact n7097_0_0j2
  · exact n7097_0_0j3
  · exact n7097_0_0j4
  · exact n7097_0_0j5
  · exact n7097_0_0j6
  · exact n7097_0_0j7
  · exact n7097_0_0j8
  · exact n7097_0_0j9
  · exact n7097_0_0j10
private theorem n7098_0_0j0 : SpanFeatureComponent (atomOwner ⟨7098,by decide⟩) 131 (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) (⟨7273151,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7098_0_0v (by simp) n7098_0_0t0
private theorem n7098_0_0j1 : SpanFeatureComponent (atomOwner ⟨7098,by decide⟩) 131 (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) (⟨7273151,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7098_0_0v (by simp) n7098_0_0t1
private theorem n7098_0_0j2 : SpanFeatureComponent (atomOwner ⟨7098,by decide⟩) 131 (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) (⟨7273151,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7098_0_0v (by simp) n7098_0_0t2
private theorem n7098_0_0j3 : SpanFeatureComponent (atomOwner ⟨7098,by decide⟩) 131 (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) (⟨7273151,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7098_0_0v (by simp) n7098_0_0t3
private theorem n7098_0_0j5 : SpanFeatureComponent (atomOwner ⟨7098,by decide⟩) 131 (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) (⟨7273151,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7098_0_0v (by simp) n7098_0_0t5
private theorem n7098_0_0j6 : SpanFeatureComponent (atomOwner ⟨7098,by decide⟩) 131 (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) (⟨7273151,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7098_0_0v (fun _ => activeSpan131) n7098_0_0t6
private theorem n7098_0_0j7 : SpanFeatureComponent (atomOwner ⟨7098,by decide⟩) 131 (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) (⟨7273151,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7098_0_0v (by simp) n7098_0_0t7
private theorem n7098_0_0j8 : SpanFeatureComponent (atomOwner ⟨7098,by decide⟩) 131 (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) (⟨7273151,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7098_0_0v (by simp) n7098_0_0t8
private theorem n7098_0_0j9 : SpanFeatureComponent (atomOwner ⟨7098,by decide⟩) 131 (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) (⟨7273151,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7098_0_0v (by simp) n7098_0_0t9
private theorem n7098_0_0j4 : SpanFeatureComponent (atomOwner ⟨7098,by decide⟩) 131 (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) (⟨7273151,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7098_valid endpointValue7099_valid endpointPass7098_4
private theorem n7098_0_0j10 : SpanFeatureComponent (atomOwner ⟨7098,by decide⟩) 131 (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) (⟨7273151,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7098_valid endpointValue7099_valid endpointPass7098_10
theorem atomReplay7098 : Numerics.SpanFeatureBounds (atomOwner ⟨7098,by decide⟩) (atomSpan ⟨7098,by decide⟩) (atomLeft ⟨7098,by decide⟩) (atomRight ⟨7098,by decide⟩) := by
  have hs : atomSpan ⟨7098,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7098,by decide⟩ = (⟨1103347587,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7098,by decide⟩ = (⟨7273151,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7098_0_0j0
  · exact n7098_0_0j1
  · exact n7098_0_0j2
  · exact n7098_0_0j3
  · exact n7098_0_0j4
  · exact n7098_0_0j5
  · exact n7098_0_0j6
  · exact n7098_0_0j7
  · exact n7098_0_0j8
  · exact n7098_0_0j9
  · exact n7098_0_0j10
private theorem n7099_0_0j0 : SpanFeatureComponent (atomOwner ⟨7099,by decide⟩) 131 (⟨7273151,11059200,by decide,by decide⟩ : ℚ) (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7099_0_0v (by simp) n7099_0_0t0
private theorem n7099_0_0j1 : SpanFeatureComponent (atomOwner ⟨7099,by decide⟩) 131 (⟨7273151,11059200,by decide,by decide⟩ : ℚ) (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7099_0_0v (by simp) n7099_0_0t1
private theorem n7099_0_0j2 : SpanFeatureComponent (atomOwner ⟨7099,by decide⟩) 131 (⟨7273151,11059200,by decide,by decide⟩ : ℚ) (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7099_0_0v (by simp) n7099_0_0t2
private theorem n7099_0_0j3 : SpanFeatureComponent (atomOwner ⟨7099,by decide⟩) 131 (⟨7273151,11059200,by decide,by decide⟩ : ℚ) (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7099_0_0v (by simp) n7099_0_0t3
private theorem n7099_0_0j5 : SpanFeatureComponent (atomOwner ⟨7099,by decide⟩) 131 (⟨7273151,11059200,by decide,by decide⟩ : ℚ) (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7099_0_0v (by simp) n7099_0_0t5
private theorem n7099_0_0j6 : SpanFeatureComponent (atomOwner ⟨7099,by decide⟩) 131 (⟨7273151,11059200,by decide,by decide⟩ : ℚ) (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7099_0_0v (fun _ => activeSpan131) n7099_0_0t6
private theorem n7099_0_0j7 : SpanFeatureComponent (atomOwner ⟨7099,by decide⟩) 131 (⟨7273151,11059200,by decide,by decide⟩ : ℚ) (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7099_0_0v (by simp) n7099_0_0t7
private theorem n7099_0_0j8 : SpanFeatureComponent (atomOwner ⟨7099,by decide⟩) 131 (⟨7273151,11059200,by decide,by decide⟩ : ℚ) (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7099_0_0v (by simp) n7099_0_0t8
private theorem n7099_0_0j9 : SpanFeatureComponent (atomOwner ⟨7099,by decide⟩) 131 (⟨7273151,11059200,by decide,by decide⟩ : ℚ) (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7099_0_0v (by simp) n7099_0_0t9
private theorem n7099_0_0j4 : SpanFeatureComponent (atomOwner ⟨7099,by decide⟩) 131 (⟨7273151,11059200,by decide,by decide⟩ : ℚ) (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7099_valid endpointValue7100_valid endpointPass7099_4
private theorem n7099_0_0j10 : SpanFeatureComponent (atomOwner ⟨7099,by decide⟩) 131 (⟨7273151,11059200,by decide,by decide⟩ : ℚ) (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7099_valid endpointValue7100_valid endpointPass7099_10
theorem atomReplay7099 : Numerics.SpanFeatureBounds (atomOwner ⟨7099,by decide⟩) (atomSpan ⟨7099,by decide⟩) (atomLeft ⟨7099,by decide⟩) (atomRight ⟨7099,by decide⟩) := by
  have hs : atomSpan ⟨7099,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7099,by decide⟩ = (⟨7273151,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7099,by decide⟩ = (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7099_0_0j0
  · exact n7099_0_0j1
  · exact n7099_0_0j2
  · exact n7099_0_0j3
  · exact n7099_0_0j4
  · exact n7099_0_0j5
  · exact n7099_0_0j6
  · exact n7099_0_0j7
  · exact n7099_0_0j8
  · exact n7099_0_0j9
  · exact n7099_0_0j10
private theorem n7100_0_0j0 : SpanFeatureComponent (atomOwner ⟨7100,by decide⟩) 131 (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) (⟨137924581,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7100_0_0v (by simp) n7100_0_0t0
private theorem n7100_0_0j1 : SpanFeatureComponent (atomOwner ⟨7100,by decide⟩) 131 (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) (⟨137924581,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7100_0_0v (by simp) n7100_0_0t1
private theorem n7100_0_0j2 : SpanFeatureComponent (atomOwner ⟨7100,by decide⟩) 131 (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) (⟨137924581,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7100_0_0v (by simp) n7100_0_0t2
private theorem n7100_0_0j3 : SpanFeatureComponent (atomOwner ⟨7100,by decide⟩) 131 (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) (⟨137924581,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7100_0_0v (by simp) n7100_0_0t3
private theorem n7100_0_0j5 : SpanFeatureComponent (atomOwner ⟨7100,by decide⟩) 131 (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) (⟨137924581,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7100_0_0v (by simp) n7100_0_0t5
private theorem n7100_0_0j6 : SpanFeatureComponent (atomOwner ⟨7100,by decide⟩) 131 (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) (⟨137924581,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7100_0_0v (fun _ => activeSpan131) n7100_0_0t6
private theorem n7100_0_0j7 : SpanFeatureComponent (atomOwner ⟨7100,by decide⟩) 131 (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) (⟨137924581,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7100_0_0v (by simp) n7100_0_0t7
private theorem n7100_0_0j8 : SpanFeatureComponent (atomOwner ⟨7100,by decide⟩) 131 (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) (⟨137924581,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7100_0_0v (by simp) n7100_0_0t8
private theorem n7100_0_0j9 : SpanFeatureComponent (atomOwner ⟨7100,by decide⟩) 131 (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) (⟨137924581,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7100_0_0v (by simp) n7100_0_0t9
private theorem n7100_0_0j4 : SpanFeatureComponent (atomOwner ⟨7100,by decide⟩) 131 (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) (⟨137924581,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7100_valid endpointValue7101_valid endpointPass7100_4
private theorem n7100_0_0j10 : SpanFeatureComponent (atomOwner ⟨7100,by decide⟩) 131 (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) (⟨137924581,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7100_valid endpointValue7101_valid endpointPass7100_10
theorem atomReplay7100 : Numerics.SpanFeatureBounds (atomOwner ⟨7100,by decide⟩) (atomSpan ⟨7100,by decide⟩) (atomLeft ⟨7100,by decide⟩) (atomRight ⟨7100,by decide⟩) := by
  have hs : atomSpan ⟨7100,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7100,by decide⟩ = (⟨29791268047,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7100,by decide⟩ = (⟨137924581,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7100_0_0j0
  · exact n7100_0_0j1
  · exact n7100_0_0j2
  · exact n7100_0_0j3
  · exact n7100_0_0j4
  · exact n7100_0_0j5
  · exact n7100_0_0j6
  · exact n7100_0_0j7
  · exact n7100_0_0j8
  · exact n7100_0_0j9
  · exact n7100_0_0j10
private theorem n7101_0_0j0 : SpanFeatureComponent (atomOwner ⟨7101,by decide⟩) 131 (⟨137924581,209715200,by decide,by decide⟩ : ℚ) (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7101_0_0v (by simp) n7101_0_0t0
private theorem n7101_0_0j1 : SpanFeatureComponent (atomOwner ⟨7101,by decide⟩) 131 (⟨137924581,209715200,by decide,by decide⟩ : ℚ) (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7101_0_0v (by simp) n7101_0_0t1
private theorem n7101_0_0j2 : SpanFeatureComponent (atomOwner ⟨7101,by decide⟩) 131 (⟨137924581,209715200,by decide,by decide⟩ : ℚ) (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7101_0_0v (by simp) n7101_0_0t2
private theorem n7101_0_0j3 : SpanFeatureComponent (atomOwner ⟨7101,by decide⟩) 131 (⟨137924581,209715200,by decide,by decide⟩ : ℚ) (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7101_0_0v (by simp) n7101_0_0t3
private theorem n7101_0_0j5 : SpanFeatureComponent (atomOwner ⟨7101,by decide⟩) 131 (⟨137924581,209715200,by decide,by decide⟩ : ℚ) (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7101_0_0v (by simp) n7101_0_0t5
private theorem n7101_0_0j6 : SpanFeatureComponent (atomOwner ⟨7101,by decide⟩) 131 (⟨137924581,209715200,by decide,by decide⟩ : ℚ) (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7101_0_0v (fun _ => activeSpan131) n7101_0_0t6
private theorem n7101_0_0j7 : SpanFeatureComponent (atomOwner ⟨7101,by decide⟩) 131 (⟨137924581,209715200,by decide,by decide⟩ : ℚ) (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7101_0_0v (by simp) n7101_0_0t7
private theorem n7101_0_0j8 : SpanFeatureComponent (atomOwner ⟨7101,by decide⟩) 131 (⟨137924581,209715200,by decide,by decide⟩ : ℚ) (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7101_0_0v (by simp) n7101_0_0t8
private theorem n7101_0_0j9 : SpanFeatureComponent (atomOwner ⟨7101,by decide⟩) 131 (⟨137924581,209715200,by decide,by decide⟩ : ℚ) (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7101_0_0v (by simp) n7101_0_0t9
private theorem n7101_0_0j4 : SpanFeatureComponent (atomOwner ⟨7101,by decide⟩) 131 (⟨137924581,209715200,by decide,by decide⟩ : ℚ) (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7101_valid endpointValue7102_valid endpointPass7101_4
private theorem n7101_0_0j10 : SpanFeatureComponent (atomOwner ⟨7101,by decide⟩) 131 (⟨137924581,209715200,by decide,by decide⟩ : ℚ) (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7101_valid endpointValue7102_valid endpointPass7101_10
theorem atomReplay7101 : Numerics.SpanFeatureBounds (atomOwner ⟨7101,by decide⟩) (atomSpan ⟨7101,by decide⟩) (atomLeft ⟨7101,by decide⟩) (atomRight ⟨7101,by decide⟩) := by
  have hs : atomSpan ⟨7101,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7101,by decide⟩ = (⟨137924581,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7101,by decide⟩ = (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7101_0_0j0
  · exact n7101_0_0j1
  · exact n7101_0_0j2
  · exact n7101_0_0j3
  · exact n7101_0_0j4
  · exact n7101_0_0j5
  · exact n7101_0_0j6
  · exact n7101_0_0j7
  · exact n7101_0_0j8
  · exact n7101_0_0j9
  · exact n7101_0_0j10
private theorem n7102_0_0j0 : SpanFeatureComponent (atomOwner ⟨7102,by decide⟩) 131 (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) (⟨465509251,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7102_0_0v (by simp) n7102_0_0t0
private theorem n7102_0_0j1 : SpanFeatureComponent (atomOwner ⟨7102,by decide⟩) 131 (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) (⟨465509251,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7102_0_0v (by simp) n7102_0_0t1
private theorem n7102_0_0j2 : SpanFeatureComponent (atomOwner ⟨7102,by decide⟩) 131 (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) (⟨465509251,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7102_0_0v (by simp) n7102_0_0t2
private theorem n7102_0_0j3 : SpanFeatureComponent (atomOwner ⟨7102,by decide⟩) 131 (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) (⟨465509251,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7102_0_0v (by simp) n7102_0_0t3
private theorem n7102_0_0j5 : SpanFeatureComponent (atomOwner ⟨7102,by decide⟩) 131 (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) (⟨465509251,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7102_0_0v (by simp) n7102_0_0t5
private theorem n7102_0_0j6 : SpanFeatureComponent (atomOwner ⟨7102,by decide⟩) 131 (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) (⟨465509251,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7102_0_0v (fun _ => activeSpan131) n7102_0_0t6
private theorem n7102_0_0j7 : SpanFeatureComponent (atomOwner ⟨7102,by decide⟩) 131 (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) (⟨465509251,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7102_0_0v (by simp) n7102_0_0t7
private theorem n7102_0_0j8 : SpanFeatureComponent (atomOwner ⟨7102,by decide⟩) 131 (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) (⟨465509251,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7102_0_0v (by simp) n7102_0_0t8
private theorem n7102_0_0j9 : SpanFeatureComponent (atomOwner ⟨7102,by decide⟩) 131 (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) (⟨465509251,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7102_0_0v (by simp) n7102_0_0t9
private theorem n7102_0_0j4 : SpanFeatureComponent (atomOwner ⟨7102,by decide⟩) 131 (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) (⟨465509251,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7102_valid endpointValue7103_valid endpointPass7102_4
private theorem n7102_0_0j10 : SpanFeatureComponent (atomOwner ⟨7102,by decide⟩) 131 (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) (⟨465509251,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7102_valid endpointValue7103_valid endpointPass7102_10
theorem atomReplay7102 : Numerics.SpanFeatureBounds (atomOwner ⟨7102,by decide⟩) (atomSpan ⟨7102,by decide⟩) (atomLeft ⟨7102,by decide⟩) (atomRight ⟨7102,by decide⟩) := by
  have hs : atomSpan ⟨7102,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7102,by decide⟩ = (⟨29792150837,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7102,by decide⟩ = (⟨465509251,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7102_0_0j0
  · exact n7102_0_0j1
  · exact n7102_0_0j2
  · exact n7102_0_0j3
  · exact n7102_0_0j4
  · exact n7102_0_0j5
  · exact n7102_0_0j6
  · exact n7102_0_0j7
  · exact n7102_0_0j8
  · exact n7102_0_0j9
  · exact n7102_0_0j10
private theorem n7103_0_0j0 : SpanFeatureComponent (atomOwner ⟨7103,by decide⟩) 131 (⟨465509251,707788800,by decide,by decide⟩ : ℚ) (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7103_0_0v (by simp) n7103_0_0t0
private theorem n7103_0_0j1 : SpanFeatureComponent (atomOwner ⟨7103,by decide⟩) 131 (⟨465509251,707788800,by decide,by decide⟩ : ℚ) (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7103_0_0v (by simp) n7103_0_0t1
private theorem n7103_0_0j2 : SpanFeatureComponent (atomOwner ⟨7103,by decide⟩) 131 (⟨465509251,707788800,by decide,by decide⟩ : ℚ) (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7103_0_0v (by simp) n7103_0_0t2
private theorem n7103_0_0j3 : SpanFeatureComponent (atomOwner ⟨7103,by decide⟩) 131 (⟨465509251,707788800,by decide,by decide⟩ : ℚ) (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7103_0_0v (by simp) n7103_0_0t3
private theorem n7103_0_0j5 : SpanFeatureComponent (atomOwner ⟨7103,by decide⟩) 131 (⟨465509251,707788800,by decide,by decide⟩ : ℚ) (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7103_0_0v (by simp) n7103_0_0t5
private theorem n7103_0_0j6 : SpanFeatureComponent (atomOwner ⟨7103,by decide⟩) 131 (⟨465509251,707788800,by decide,by decide⟩ : ℚ) (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7103_0_0v (fun _ => activeSpan131) n7103_0_0t6
private theorem n7103_0_0j7 : SpanFeatureComponent (atomOwner ⟨7103,by decide⟩) 131 (⟨465509251,707788800,by decide,by decide⟩ : ℚ) (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7103_0_0v (by simp) n7103_0_0t7
private theorem n7103_0_0j8 : SpanFeatureComponent (atomOwner ⟨7103,by decide⟩) 131 (⟨465509251,707788800,by decide,by decide⟩ : ℚ) (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7103_0_0v (by simp) n7103_0_0t8
private theorem n7103_0_0j9 : SpanFeatureComponent (atomOwner ⟨7103,by decide⟩) 131 (⟨465509251,707788800,by decide,by decide⟩ : ℚ) (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7103_0_0v (by simp) n7103_0_0t9
private theorem n7103_0_0j4 : SpanFeatureComponent (atomOwner ⟨7103,by decide⟩) 131 (⟨465509251,707788800,by decide,by decide⟩ : ℚ) (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7103_valid endpointValue7104_valid endpointPass7103_4
private theorem n7103_0_0j10 : SpanFeatureComponent (atomOwner ⟨7103,by decide⟩) 131 (⟨465509251,707788800,by decide,by decide⟩ : ℚ) (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7103_valid endpointValue7104_valid endpointPass7103_10
theorem atomReplay7103 : Numerics.SpanFeatureBounds (atomOwner ⟨7103,by decide⟩) (atomSpan ⟨7103,by decide⟩) (atomLeft ⟨7103,by decide⟩) (atomRight ⟨7103,by decide⟩) := by
  have hs : atomSpan ⟨7103,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7103,by decide⟩ = (⟨465509251,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7103,by decide⟩ = (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7103_0_0j0
  · exact n7103_0_0j1
  · exact n7103_0_0j2
  · exact n7103_0_0j3
  · exact n7103_0_0j4
  · exact n7103_0_0j5
  · exact n7103_0_0j6
  · exact n7103_0_0j7
  · exact n7103_0_0j8
  · exact n7103_0_0j9
  · exact n7103_0_0j10

theorem replayPart221 : CoversIndices AtomReplayed 7072 7104 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7072 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7072
  · intro h
    exact atomReplay7073
  · intro h
    exact atomReplay7074
  · intro h
    exact atomReplay7075
  · intro h
    exact atomReplay7076
  · intro h
    exact atomReplay7077
  · intro h
    exact atomReplay7078
  · intro h
    exact atomReplay7079
  · intro h
    exact atomReplay7080
  · intro h
    exact atomReplay7081
  · intro h
    exact atomReplay7082
  · intro h
    exact atomReplay7083
  · intro h
    exact atomReplay7084
  · intro h
    exact atomReplay7085
  · intro h
    exact atomReplay7086
  · intro h
    exact atomReplay7087
  · intro h
    exact atomReplay7088
  · intro h
    exact atomReplay7089
  · intro h
    exact atomReplay7090
  · intro h
    exact atomReplay7091
  · intro h
    exact atomReplay7092
  · intro h
    exact atomReplay7093
  · intro h
    exact atomReplay7094
  · intro h
    exact atomReplay7095
  · intro h
    exact atomReplay7096
  · intro h
    exact atomReplay7097
  · intro h
    exact atomReplay7098
  · intro h
    exact atomReplay7099
  · intro h
    exact atomReplay7100
  · intro h
    exact atomReplay7101
  · intro h
    exact atomReplay7102
  · intro h
    exact atomReplay7103
end Frankl.CertificateFeature
