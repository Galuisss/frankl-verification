import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part229
import Frankl.CertificateFeatureReplay.Part227
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7328_0_0j0 : SpanFeatureComponent (atomOwner ⟨7328,by decide⟩) 131 (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) (⟨138322631,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7328_0_0v (by simp) n7328_0_0t0
private theorem n7328_0_0j1 : SpanFeatureComponent (atomOwner ⟨7328,by decide⟩) 131 (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) (⟨138322631,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7328_0_0v (by simp) n7328_0_0t1
private theorem n7328_0_0j2 : SpanFeatureComponent (atomOwner ⟨7328,by decide⟩) 131 (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) (⟨138322631,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7328_0_0v (by simp) n7328_0_0t2
private theorem n7328_0_0j3 : SpanFeatureComponent (atomOwner ⟨7328,by decide⟩) 131 (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) (⟨138322631,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7328_0_0v (by simp) n7328_0_0t3
private theorem n7328_0_0j5 : SpanFeatureComponent (atomOwner ⟨7328,by decide⟩) 131 (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) (⟨138322631,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7328_0_0v (by simp) n7328_0_0t5
private theorem n7328_0_0j6 : SpanFeatureComponent (atomOwner ⟨7328,by decide⟩) 131 (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) (⟨138322631,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7328_0_0v (fun _ => activeSpan131) n7328_0_0t6
private theorem n7328_0_0j7 : SpanFeatureComponent (atomOwner ⟨7328,by decide⟩) 131 (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) (⟨138322631,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7328_0_0v (by simp) n7328_0_0t7
private theorem n7328_0_0j8 : SpanFeatureComponent (atomOwner ⟨7328,by decide⟩) 131 (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) (⟨138322631,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7328_0_0v (by simp) n7328_0_0t8
private theorem n7328_0_0j9 : SpanFeatureComponent (atomOwner ⟨7328,by decide⟩) 131 (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) (⟨138322631,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7328_0_0v (by simp) n7328_0_0t9
private theorem n7328_0_0j4 : SpanFeatureComponent (atomOwner ⟨7328,by decide⟩) 131 (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) (⟨138322631,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7328_valid endpointValue7329_valid endpointPass7328_4
private theorem n7328_0_0j10 : SpanFeatureComponent (atomOwner ⟨7328,by decide⟩) 131 (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) (⟨138322631,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7328_valid endpointValue7329_valid endpointPass7328_10
theorem atomReplay7328 : Numerics.SpanFeatureBounds (atomOwner ⟨7328,by decide⟩) (atomSpan ⟨7328,by decide⟩) (atomLeft ⟨7328,by decide⟩) (atomRight ⟨7328,by decide⟩) := by
  have hs : atomSpan ⟨7328,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7328,by decide⟩ = (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7328,by decide⟩ = (⟨138322631,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7328_0_0j0
  · exact n7328_0_0j1
  · exact n7328_0_0j2
  · exact n7328_0_0j3
  · exact n7328_0_0j4
  · exact n7328_0_0j5
  · exact n7328_0_0j6
  · exact n7328_0_0j7
  · exact n7328_0_0j8
  · exact n7328_0_0j9
  · exact n7328_0_0j10
private theorem n7329_0_0j0 : SpanFeatureComponent (atomOwner ⟨7329,by decide⟩) 131 (⟨138322631,209715200,by decide,by decide⟩ : ℚ) (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7329_0_0v (by simp) n7329_0_0t0
private theorem n7329_0_0j1 : SpanFeatureComponent (atomOwner ⟨7329,by decide⟩) 131 (⟨138322631,209715200,by decide,by decide⟩ : ℚ) (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7329_0_0v (by simp) n7329_0_0t1
private theorem n7329_0_0j2 : SpanFeatureComponent (atomOwner ⟨7329,by decide⟩) 131 (⟨138322631,209715200,by decide,by decide⟩ : ℚ) (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7329_0_0v (by simp) n7329_0_0t2
private theorem n7329_0_0j3 : SpanFeatureComponent (atomOwner ⟨7329,by decide⟩) 131 (⟨138322631,209715200,by decide,by decide⟩ : ℚ) (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7329_0_0v (by simp) n7329_0_0t3
private theorem n7329_0_0j5 : SpanFeatureComponent (atomOwner ⟨7329,by decide⟩) 131 (⟨138322631,209715200,by decide,by decide⟩ : ℚ) (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7329_0_0v (by simp) n7329_0_0t5
private theorem n7329_0_0j6 : SpanFeatureComponent (atomOwner ⟨7329,by decide⟩) 131 (⟨138322631,209715200,by decide,by decide⟩ : ℚ) (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7329_0_0v (fun _ => activeSpan131) n7329_0_0t6
private theorem n7329_0_0j7 : SpanFeatureComponent (atomOwner ⟨7329,by decide⟩) 131 (⟨138322631,209715200,by decide,by decide⟩ : ℚ) (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7329_0_0v (by simp) n7329_0_0t7
private theorem n7329_0_0j8 : SpanFeatureComponent (atomOwner ⟨7329,by decide⟩) 131 (⟨138322631,209715200,by decide,by decide⟩ : ℚ) (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7329_0_0v (by simp) n7329_0_0t8
private theorem n7329_0_0j9 : SpanFeatureComponent (atomOwner ⟨7329,by decide⟩) 131 (⟨138322631,209715200,by decide,by decide⟩ : ℚ) (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7329_0_0v (by simp) n7329_0_0t9
private theorem n7329_0_0j4 : SpanFeatureComponent (atomOwner ⟨7329,by decide⟩) 131 (⟨138322631,209715200,by decide,by decide⟩ : ℚ) (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7329_valid endpointValue7330_valid endpointPass7329_4
private theorem n7329_0_0j10 : SpanFeatureComponent (atomOwner ⟨7329,by decide⟩) 131 (⟨138322631,209715200,by decide,by decide⟩ : ℚ) (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7329_valid endpointValue7330_valid endpointPass7329_10
theorem atomReplay7329 : Numerics.SpanFeatureBounds (atomOwner ⟨7329,by decide⟩) (atomSpan ⟨7329,by decide⟩) (atomLeft ⟨7329,by decide⟩) (atomRight ⟨7329,by decide⟩) := by
  have hs : atomSpan ⟨7329,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7329,by decide⟩ = (⟨138322631,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7329,by decide⟩ = (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7329_0_0j0
  · exact n7329_0_0j1
  · exact n7329_0_0j2
  · exact n7329_0_0j3
  · exact n7329_0_0j4
  · exact n7329_0_0j5
  · exact n7329_0_0j6
  · exact n7329_0_0j7
  · exact n7329_0_0j8
  · exact n7329_0_0j9
  · exact n7329_0_0j10
private theorem n7330_0_0j0 : SpanFeatureComponent (atomOwner ⟨7330,by decide⟩) 131 (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) (⟨58355873,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7330_0_0v (by simp) n7330_0_0t0
private theorem n7330_0_0j1 : SpanFeatureComponent (atomOwner ⟨7330,by decide⟩) 131 (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) (⟨58355873,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7330_0_0v (by simp) n7330_0_0t1
private theorem n7330_0_0j2 : SpanFeatureComponent (atomOwner ⟨7330,by decide⟩) 131 (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) (⟨58355873,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7330_0_0v (by simp) n7330_0_0t2
private theorem n7330_0_0j3 : SpanFeatureComponent (atomOwner ⟨7330,by decide⟩) 131 (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) (⟨58355873,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7330_0_0v (by simp) n7330_0_0t3
private theorem n7330_0_0j5 : SpanFeatureComponent (atomOwner ⟨7330,by decide⟩) 131 (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) (⟨58355873,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7330_0_0v (by simp) n7330_0_0t5
private theorem n7330_0_0j6 : SpanFeatureComponent (atomOwner ⟨7330,by decide⟩) 131 (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) (⟨58355873,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7330_0_0v (fun _ => activeSpan131) n7330_0_0t6
private theorem n7330_0_0j7 : SpanFeatureComponent (atomOwner ⟨7330,by decide⟩) 131 (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) (⟨58355873,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7330_0_0v (by simp) n7330_0_0t7
private theorem n7330_0_0j8 : SpanFeatureComponent (atomOwner ⟨7330,by decide⟩) 131 (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) (⟨58355873,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7330_0_0v (by simp) n7330_0_0t8
private theorem n7330_0_0j9 : SpanFeatureComponent (atomOwner ⟨7330,by decide⟩) 131 (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) (⟨58355873,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7330_0_0v (by simp) n7330_0_0t9
private theorem n7330_0_0j4 : SpanFeatureComponent (atomOwner ⟨7330,by decide⟩) 131 (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) (⟨58355873,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7330_valid endpointValue7331_valid endpointPass7330_4
private theorem n7330_0_0j10 : SpanFeatureComponent (atomOwner ⟨7330,by decide⟩) 131 (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) (⟨58355873,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7330_valid endpointValue7331_valid endpointPass7330_10
theorem atomReplay7330 : Numerics.SpanFeatureBounds (atomOwner ⟨7330,by decide⟩) (atomSpan ⟨7330,by decide⟩) (atomLeft ⟨7330,by decide⟩) (atomRight ⟨7330,by decide⟩) := by
  have hs : atomSpan ⟨7330,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7330,by decide⟩ = (⟨29877948377,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7330,by decide⟩ = (⟨58355873,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7330_0_0j0
  · exact n7330_0_0j1
  · exact n7330_0_0j2
  · exact n7330_0_0j3
  · exact n7330_0_0j4
  · exact n7330_0_0j5
  · exact n7330_0_0j6
  · exact n7330_0_0j7
  · exact n7330_0_0j8
  · exact n7330_0_0j9
  · exact n7330_0_0j10
private theorem n7331_0_0j0 : SpanFeatureComponent (atomOwner ⟨7331,by decide⟩) 131 (⟨58355873,88473600,by decide,by decide⟩ : ℚ) (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7331_0_0v (by simp) n7331_0_0t0
private theorem n7331_0_0j1 : SpanFeatureComponent (atomOwner ⟨7331,by decide⟩) 131 (⟨58355873,88473600,by decide,by decide⟩ : ℚ) (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7331_0_0v (by simp) n7331_0_0t1
private theorem n7331_0_0j2 : SpanFeatureComponent (atomOwner ⟨7331,by decide⟩) 131 (⟨58355873,88473600,by decide,by decide⟩ : ℚ) (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7331_0_0v (by simp) n7331_0_0t2
private theorem n7331_0_0j3 : SpanFeatureComponent (atomOwner ⟨7331,by decide⟩) 131 (⟨58355873,88473600,by decide,by decide⟩ : ℚ) (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7331_0_0v (by simp) n7331_0_0t3
private theorem n7331_0_0j5 : SpanFeatureComponent (atomOwner ⟨7331,by decide⟩) 131 (⟨58355873,88473600,by decide,by decide⟩ : ℚ) (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7331_0_0v (by simp) n7331_0_0t5
private theorem n7331_0_0j6 : SpanFeatureComponent (atomOwner ⟨7331,by decide⟩) 131 (⟨58355873,88473600,by decide,by decide⟩ : ℚ) (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7331_0_0v (fun _ => activeSpan131) n7331_0_0t6
private theorem n7331_0_0j7 : SpanFeatureComponent (atomOwner ⟨7331,by decide⟩) 131 (⟨58355873,88473600,by decide,by decide⟩ : ℚ) (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7331_0_0v (by simp) n7331_0_0t7
private theorem n7331_0_0j8 : SpanFeatureComponent (atomOwner ⟨7331,by decide⟩) 131 (⟨58355873,88473600,by decide,by decide⟩ : ℚ) (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7331_0_0v (by simp) n7331_0_0t8
private theorem n7331_0_0j9 : SpanFeatureComponent (atomOwner ⟨7331,by decide⟩) 131 (⟨58355873,88473600,by decide,by decide⟩ : ℚ) (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7331_0_0v (by simp) n7331_0_0t9
private theorem n7331_0_0j4 : SpanFeatureComponent (atomOwner ⟨7331,by decide⟩) 131 (⟨58355873,88473600,by decide,by decide⟩ : ℚ) (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7331_valid endpointValue7332_valid endpointPass7331_4
private theorem n7331_0_0j10 : SpanFeatureComponent (atomOwner ⟨7331,by decide⟩) 131 (⟨58355873,88473600,by decide,by decide⟩ : ℚ) (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7331_valid endpointValue7332_valid endpointPass7331_10
theorem atomReplay7331 : Numerics.SpanFeatureBounds (atomOwner ⟨7331,by decide⟩) (atomSpan ⟨7331,by decide⟩) (atomLeft ⟨7331,by decide⟩) (atomRight ⟨7331,by decide⟩) := by
  have hs : atomSpan ⟨7331,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7331,by decide⟩ = (⟨58355873,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7331,by decide⟩ = (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7331_0_0j0
  · exact n7331_0_0j1
  · exact n7331_0_0j2
  · exact n7331_0_0j3
  · exact n7331_0_0j4
  · exact n7331_0_0j5
  · exact n7331_0_0j6
  · exact n7331_0_0j7
  · exact n7331_0_0j8
  · exact n7331_0_0j9
  · exact n7331_0_0j10
private theorem n7332_0_0j0 : SpanFeatureComponent (atomOwner ⟨7332,by decide⟩) 131 (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7332_0_0v (by simp) n7332_0_0t0
private theorem n7332_0_0j1 : SpanFeatureComponent (atomOwner ⟨7332,by decide⟩) 131 (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7332_0_0v (by simp) n7332_0_0t1
private theorem n7332_0_0j2 : SpanFeatureComponent (atomOwner ⟨7332,by decide⟩) 131 (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7332_0_0v (by simp) n7332_0_0t2
private theorem n7332_0_0j3 : SpanFeatureComponent (atomOwner ⟨7332,by decide⟩) 131 (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7332_0_0v (by simp) n7332_0_0t3
private theorem n7332_0_0j5 : SpanFeatureComponent (atomOwner ⟨7332,by decide⟩) 131 (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7332_0_0v (by simp) n7332_0_0t5
private theorem n7332_0_0j6 : SpanFeatureComponent (atomOwner ⟨7332,by decide⟩) 131 (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7332_0_0v (fun _ => activeSpan131) n7332_0_0t6
private theorem n7332_0_0j7 : SpanFeatureComponent (atomOwner ⟨7332,by decide⟩) 131 (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7332_0_0v (by simp) n7332_0_0t7
private theorem n7332_0_0j8 : SpanFeatureComponent (atomOwner ⟨7332,by decide⟩) 131 (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7332_0_0v (by simp) n7332_0_0t8
private theorem n7332_0_0j9 : SpanFeatureComponent (atomOwner ⟨7332,by decide⟩) 131 (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7332_0_0v (by simp) n7332_0_0t9
private theorem n7332_0_0j4 : SpanFeatureComponent (atomOwner ⟨7332,by decide⟩) 131 (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7332_valid endpointValue7333_valid endpointPass7332_4
private theorem n7332_0_0j10 : SpanFeatureComponent (atomOwner ⟨7332,by decide⟩) 131 (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7332_valid endpointValue7333_valid endpointPass7332_10
theorem atomReplay7332 : Numerics.SpanFeatureBounds (atomOwner ⟨7332,by decide⟩) (atomSpan ⟨7332,by decide⟩) (atomLeft ⟨7332,by decide⟩) (atomRight ⟨7332,by decide⟩) := by
  have hs : atomSpan ⟨7332,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7332,by decide⟩ = (⟨1106609781,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7332,by decide⟩ = (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7332_0_0j0
  · exact n7332_0_0j1
  · exact n7332_0_0j2
  · exact n7332_0_0j3
  · exact n7332_0_0j4
  · exact n7332_0_0j5
  · exact n7332_0_0j6
  · exact n7332_0_0j7
  · exact n7332_0_0j8
  · exact n7332_0_0j9
  · exact n7332_0_0j10
private theorem n7333_0_0j0 : SpanFeatureComponent (atomOwner ⟨7333,by decide⟩) 131 (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7333_0_0v (by simp) n7333_0_0t0
private theorem n7333_0_0j1 : SpanFeatureComponent (atomOwner ⟨7333,by decide⟩) 131 (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7333_0_0v (by simp) n7333_0_0t1
private theorem n7333_0_0j2 : SpanFeatureComponent (atomOwner ⟨7333,by decide⟩) 131 (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7333_0_0v (by simp) n7333_0_0t2
private theorem n7333_0_0j3 : SpanFeatureComponent (atomOwner ⟨7333,by decide⟩) 131 (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7333_0_0v (by simp) n7333_0_0t3
private theorem n7333_0_0j5 : SpanFeatureComponent (atomOwner ⟨7333,by decide⟩) 131 (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7333_0_0v (by simp) n7333_0_0t5
private theorem n7333_0_0j6 : SpanFeatureComponent (atomOwner ⟨7333,by decide⟩) 131 (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7333_0_0v (fun _ => activeSpan131) n7333_0_0t6
private theorem n7333_0_0j7 : SpanFeatureComponent (atomOwner ⟨7333,by decide⟩) 131 (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7333_0_0v (by simp) n7333_0_0t7
private theorem n7333_0_0j8 : SpanFeatureComponent (atomOwner ⟨7333,by decide⟩) 131 (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7333_0_0v (by simp) n7333_0_0t8
private theorem n7333_0_0j9 : SpanFeatureComponent (atomOwner ⟨7333,by decide⟩) 131 (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7333_0_0v (by simp) n7333_0_0t9
private theorem n7333_0_0j4 : SpanFeatureComponent (atomOwner ⟨7333,by decide⟩) 131 (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7333_valid endpointValue7334_valid endpointPass7333_4
private theorem n7333_0_0j10 : SpanFeatureComponent (atomOwner ⟨7333,by decide⟩) 131 (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7333_valid endpointValue7334_valid endpointPass7333_10
theorem atomReplay7333 : Numerics.SpanFeatureBounds (atomOwner ⟨7333,by decide⟩) (atomSpan ⟨7333,by decide⟩) (atomLeft ⟨7333,by decide⟩) (atomRight ⟨7333,by decide⟩) := by
  have hs : atomSpan ⟨7333,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7333,by decide⟩ = (⟨3734839963,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7333,by decide⟩ = (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7333_0_0j0
  · exact n7333_0_0j1
  · exact n7333_0_0j2
  · exact n7333_0_0j3
  · exact n7333_0_0j4
  · exact n7333_0_0j5
  · exact n7333_0_0j6
  · exact n7333_0_0j7
  · exact n7333_0_0j8
  · exact n7333_0_0j9
  · exact n7333_0_0j10
private theorem n7334_0_0j0 : SpanFeatureComponent (atomOwner ⟨7334,by decide⟩) 131 (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) (⟨17291219,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7334_0_0v (by simp) n7334_0_0t0
private theorem n7334_0_0j1 : SpanFeatureComponent (atomOwner ⟨7334,by decide⟩) 131 (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) (⟨17291219,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7334_0_0v (by simp) n7334_0_0t1
private theorem n7334_0_0j2 : SpanFeatureComponent (atomOwner ⟨7334,by decide⟩) 131 (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) (⟨17291219,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7334_0_0v (by simp) n7334_0_0t2
private theorem n7334_0_0j3 : SpanFeatureComponent (atomOwner ⟨7334,by decide⟩) 131 (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) (⟨17291219,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7334_0_0v (by simp) n7334_0_0t3
private theorem n7334_0_0j5 : SpanFeatureComponent (atomOwner ⟨7334,by decide⟩) 131 (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) (⟨17291219,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7334_0_0v (by simp) n7334_0_0t5
private theorem n7334_0_0j6 : SpanFeatureComponent (atomOwner ⟨7334,by decide⟩) 131 (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) (⟨17291219,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7334_0_0v (fun _ => activeSpan131) n7334_0_0t6
private theorem n7334_0_0j7 : SpanFeatureComponent (atomOwner ⟨7334,by decide⟩) 131 (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) (⟨17291219,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7334_0_0v (by simp) n7334_0_0t7
private theorem n7334_0_0j8 : SpanFeatureComponent (atomOwner ⟨7334,by decide⟩) 131 (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) (⟨17291219,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7334_0_0v (by simp) n7334_0_0t8
private theorem n7334_0_0j9 : SpanFeatureComponent (atomOwner ⟨7334,by decide⟩) 131 (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) (⟨17291219,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7334_0_0v (by simp) n7334_0_0t9
private theorem n7334_0_0j4 : SpanFeatureComponent (atomOwner ⟨7334,by decide⟩) 131 (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) (⟨17291219,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7334_valid endpointValue7335_valid endpointPass7334_4
private theorem n7334_0_0j10 : SpanFeatureComponent (atomOwner ⟨7334,by decide⟩) 131 (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) (⟨17291219,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7334_valid endpointValue7335_valid endpointPass7334_10
theorem atomReplay7334 : Numerics.SpanFeatureBounds (atomOwner ⟨7334,by decide⟩) (atomSpan ⟨7334,by decide⟩) (atomLeft ⟨7334,by decide⟩) (atomRight ⟨7334,by decide⟩) := by
  have hs : atomSpan ⟨7334,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7334,by decide⟩ = (⟨29878973821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7334,by decide⟩ = (⟨17291219,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7334_0_0j0
  · exact n7334_0_0j1
  · exact n7334_0_0j2
  · exact n7334_0_0j3
  · exact n7334_0_0j4
  · exact n7334_0_0j5
  · exact n7334_0_0j6
  · exact n7334_0_0j7
  · exact n7334_0_0j8
  · exact n7334_0_0j9
  · exact n7334_0_0j10
private theorem n7335_0_0j0 : SpanFeatureComponent (atomOwner ⟨7335,by decide⟩) 131 (⟨17291219,26214400,by decide,by decide⟩ : ℚ) (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7335_0_0v (by simp) n7335_0_0t0
private theorem n7335_0_0j1 : SpanFeatureComponent (atomOwner ⟨7335,by decide⟩) 131 (⟨17291219,26214400,by decide,by decide⟩ : ℚ) (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7335_0_0v (by simp) n7335_0_0t1
private theorem n7335_0_0j2 : SpanFeatureComponent (atomOwner ⟨7335,by decide⟩) 131 (⟨17291219,26214400,by decide,by decide⟩ : ℚ) (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7335_0_0v (by simp) n7335_0_0t2
private theorem n7335_0_0j3 : SpanFeatureComponent (atomOwner ⟨7335,by decide⟩) 131 (⟨17291219,26214400,by decide,by decide⟩ : ℚ) (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7335_0_0v (by simp) n7335_0_0t3
private theorem n7335_0_0j5 : SpanFeatureComponent (atomOwner ⟨7335,by decide⟩) 131 (⟨17291219,26214400,by decide,by decide⟩ : ℚ) (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7335_0_0v (by simp) n7335_0_0t5
private theorem n7335_0_0j6 : SpanFeatureComponent (atomOwner ⟨7335,by decide⟩) 131 (⟨17291219,26214400,by decide,by decide⟩ : ℚ) (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7335_0_0v (fun _ => activeSpan131) n7335_0_0t6
private theorem n7335_0_0j7 : SpanFeatureComponent (atomOwner ⟨7335,by decide⟩) 131 (⟨17291219,26214400,by decide,by decide⟩ : ℚ) (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7335_0_0v (by simp) n7335_0_0t7
private theorem n7335_0_0j8 : SpanFeatureComponent (atomOwner ⟨7335,by decide⟩) 131 (⟨17291219,26214400,by decide,by decide⟩ : ℚ) (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7335_0_0v (by simp) n7335_0_0t8
private theorem n7335_0_0j9 : SpanFeatureComponent (atomOwner ⟨7335,by decide⟩) 131 (⟨17291219,26214400,by decide,by decide⟩ : ℚ) (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7335_0_0v (by simp) n7335_0_0t9
private theorem n7335_0_0j4 : SpanFeatureComponent (atomOwner ⟨7335,by decide⟩) 131 (⟨17291219,26214400,by decide,by decide⟩ : ℚ) (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7335_valid endpointValue7336_valid endpointPass7335_4
private theorem n7335_0_0j10 : SpanFeatureComponent (atomOwner ⟨7335,by decide⟩) 131 (⟨17291219,26214400,by decide,by decide⟩ : ℚ) (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7335_valid endpointValue7336_valid endpointPass7335_10
theorem atomReplay7335 : Numerics.SpanFeatureBounds (atomOwner ⟨7335,by decide⟩) (atomSpan ⟨7335,by decide⟩) (atomLeft ⟨7335,by decide⟩) (atomRight ⟨7335,by decide⟩) := by
  have hs : atomSpan ⟨7335,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7335,by decide⟩ = (⟨17291219,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7335,by decide⟩ = (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7335_0_0j0
  · exact n7335_0_0j1
  · exact n7335_0_0j2
  · exact n7335_0_0j3
  · exact n7335_0_0j4
  · exact n7335_0_0j5
  · exact n7335_0_0j6
  · exact n7335_0_0j7
  · exact n7335_0_0j8
  · exact n7335_0_0j9
  · exact n7335_0_0j10
private theorem n7336_0_0j0 : SpanFeatureComponent (atomOwner ⟨7336,by decide⟩) 131 (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7336_0_0v (by simp) n7336_0_0t0
private theorem n7336_0_0j1 : SpanFeatureComponent (atomOwner ⟨7336,by decide⟩) 131 (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7336_0_0v (by simp) n7336_0_0t1
private theorem n7336_0_0j2 : SpanFeatureComponent (atomOwner ⟨7336,by decide⟩) 131 (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7336_0_0v (by simp) n7336_0_0t2
private theorem n7336_0_0j3 : SpanFeatureComponent (atomOwner ⟨7336,by decide⟩) 131 (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7336_0_0v (by simp) n7336_0_0t3
private theorem n7336_0_0j5 : SpanFeatureComponent (atomOwner ⟨7336,by decide⟩) 131 (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7336_0_0v (by simp) n7336_0_0t5
private theorem n7336_0_0j6 : SpanFeatureComponent (atomOwner ⟨7336,by decide⟩) 131 (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7336_0_0v (fun _ => activeSpan131) n7336_0_0t6
private theorem n7336_0_0j7 : SpanFeatureComponent (atomOwner ⟨7336,by decide⟩) 131 (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7336_0_0v (by simp) n7336_0_0t7
private theorem n7336_0_0j8 : SpanFeatureComponent (atomOwner ⟨7336,by decide⟩) 131 (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7336_0_0v (by simp) n7336_0_0t8
private theorem n7336_0_0j9 : SpanFeatureComponent (atomOwner ⟨7336,by decide⟩) 131 (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7336_0_0v (by simp) n7336_0_0t9
private theorem n7336_0_0j4 : SpanFeatureComponent (atomOwner ⟨7336,by decide⟩) 131 (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7336_valid endpointValue7337_valid endpointPass7336_4
private theorem n7336_0_0j10 : SpanFeatureComponent (atomOwner ⟨7336,by decide⟩) 131 (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7336_valid endpointValue7337_valid endpointPass7336_10
theorem atomReplay7336 : Numerics.SpanFeatureBounds (atomOwner ⟨7336,by decide⟩) (atomSpan ⟨7336,by decide⟩) (atomLeft ⟨7336,by decide⟩) (atomRight ⟨7336,by decide⟩) := by
  have hs : atomSpan ⟨7336,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7336,by decide⟩ = (⟨29879477531,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7336,by decide⟩ = (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7336_0_0j0
  · exact n7336_0_0j1
  · exact n7336_0_0j2
  · exact n7336_0_0j3
  · exact n7336_0_0j4
  · exact n7336_0_0j5
  · exact n7336_0_0j6
  · exact n7336_0_0j7
  · exact n7336_0_0j8
  · exact n7336_0_0j9
  · exact n7336_0_0j10
private theorem n7337_0_0j0 : SpanFeatureComponent (atomOwner ⟨7337,by decide⟩) 131 (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7337_0_0v (by simp) n7337_0_0t0
private theorem n7337_0_0j1 : SpanFeatureComponent (atomOwner ⟨7337,by decide⟩) 131 (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7337_0_0v (by simp) n7337_0_0t1
private theorem n7337_0_0j2 : SpanFeatureComponent (atomOwner ⟨7337,by decide⟩) 131 (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7337_0_0v (by simp) n7337_0_0t2
private theorem n7337_0_0j3 : SpanFeatureComponent (atomOwner ⟨7337,by decide⟩) 131 (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7337_0_0v (by simp) n7337_0_0t3
private theorem n7337_0_0j5 : SpanFeatureComponent (atomOwner ⟨7337,by decide⟩) 131 (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7337_0_0v (by simp) n7337_0_0t5
private theorem n7337_0_0j6 : SpanFeatureComponent (atomOwner ⟨7337,by decide⟩) 131 (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7337_0_0v (fun _ => activeSpan131) n7337_0_0t6
private theorem n7337_0_0j7 : SpanFeatureComponent (atomOwner ⟨7337,by decide⟩) 131 (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7337_0_0v (by simp) n7337_0_0t7
private theorem n7337_0_0j8 : SpanFeatureComponent (atomOwner ⟨7337,by decide⟩) 131 (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7337_0_0v (by simp) n7337_0_0t8
private theorem n7337_0_0j9 : SpanFeatureComponent (atomOwner ⟨7337,by decide⟩) 131 (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7337_0_0v (by simp) n7337_0_0t9
private theorem n7337_0_0j4 : SpanFeatureComponent (atomOwner ⟨7337,by decide⟩) 131 (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7337_valid endpointValue7338_valid endpointPass7337_4
private theorem n7337_0_0j10 : SpanFeatureComponent (atomOwner ⟨7337,by decide⟩) 131 (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7337_valid endpointValue7338_valid endpointPass7337_10
theorem atomReplay7337 : Numerics.SpanFeatureBounds (atomOwner ⟨7337,by decide⟩) (atomSpan ⟨7337,by decide⟩) (atomLeft ⟨7337,by decide⟩) (atomRight ⟨7337,by decide⟩) := by
  have hs : atomSpan ⟨7337,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7337,by decide⟩ = (⟨3734965889,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7337,by decide⟩ = (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7337_0_0j0
  · exact n7337_0_0j1
  · exact n7337_0_0j2
  · exact n7337_0_0j3
  · exact n7337_0_0j4
  · exact n7337_0_0j5
  · exact n7337_0_0j6
  · exact n7337_0_0j7
  · exact n7337_0_0j8
  · exact n7337_0_0j9
  · exact n7337_0_0j10
private theorem n7338_0_0j0 : SpanFeatureComponent (atomOwner ⟨7338,by decide⟩) 131 (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) (⟨1781,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7338_0_0v (by simp) n7338_0_0t0
private theorem n7338_0_0j1 : SpanFeatureComponent (atomOwner ⟨7338,by decide⟩) 131 (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) (⟨1781,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7338_0_0v (by simp) n7338_0_0t1
private theorem n7338_0_0j2 : SpanFeatureComponent (atomOwner ⟨7338,by decide⟩) 131 (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) (⟨1781,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7338_0_0v (by simp) n7338_0_0t2
private theorem n7338_0_0j3 : SpanFeatureComponent (atomOwner ⟨7338,by decide⟩) 131 (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) (⟨1781,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7338_0_0v (by simp) n7338_0_0t3
private theorem n7338_0_0j5 : SpanFeatureComponent (atomOwner ⟨7338,by decide⟩) 131 (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) (⟨1781,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7338_0_0v (by simp) n7338_0_0t5
private theorem n7338_0_0j6 : SpanFeatureComponent (atomOwner ⟨7338,by decide⟩) 131 (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) (⟨1781,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7338_0_0v (fun _ => activeSpan131) n7338_0_0t6
private theorem n7338_0_0j7 : SpanFeatureComponent (atomOwner ⟨7338,by decide⟩) 131 (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) (⟨1781,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7338_0_0v (by simp) n7338_0_0t7
private theorem n7338_0_0j8 : SpanFeatureComponent (atomOwner ⟨7338,by decide⟩) 131 (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) (⟨1781,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7338_0_0v (by simp) n7338_0_0t8
private theorem n7338_0_0j9 : SpanFeatureComponent (atomOwner ⟨7338,by decide⟩) 131 (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) (⟨1781,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7338_0_0v (by simp) n7338_0_0t9
private theorem n7338_0_0j4 : SpanFeatureComponent (atomOwner ⟨7338,by decide⟩) 131 (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) (⟨1781,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7338_valid endpointValue7339_valid endpointPass7338_4
private theorem n7338_0_0j10 : SpanFeatureComponent (atomOwner ⟨7338,by decide⟩) 131 (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) (⟨1781,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7338_valid endpointValue7339_valid endpointPass7338_10
theorem atomReplay7338 : Numerics.SpanFeatureBounds (atomOwner ⟨7338,by decide⟩) (atomSpan ⟨7338,by decide⟩) (atomLeft ⟨7338,by decide⟩) (atomRight ⟨7338,by decide⟩) := by
  have hs : atomSpan ⟨7338,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7338,by decide⟩ = (⟨1106665747,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7338,by decide⟩ = (⟨1781,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7338_0_0j0
  · exact n7338_0_0j1
  · exact n7338_0_0j2
  · exact n7338_0_0j3
  · exact n7338_0_0j4
  · exact n7338_0_0j5
  · exact n7338_0_0j6
  · exact n7338_0_0j7
  · exact n7338_0_0j8
  · exact n7338_0_0j9
  · exact n7338_0_0j10
private theorem n7339_0_0j0 : SpanFeatureComponent (atomOwner ⟨7339,by decide⟩) 131 (⟨1781,2700,by decide,by decide⟩ : ℚ) (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7339_0_0v (by simp) n7339_0_0t0
private theorem n7339_0_0j1 : SpanFeatureComponent (atomOwner ⟨7339,by decide⟩) 131 (⟨1781,2700,by decide,by decide⟩ : ℚ) (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7339_0_0v (by simp) n7339_0_0t1
private theorem n7339_0_0j2 : SpanFeatureComponent (atomOwner ⟨7339,by decide⟩) 131 (⟨1781,2700,by decide,by decide⟩ : ℚ) (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7339_0_0v (by simp) n7339_0_0t2
private theorem n7339_0_0j3 : SpanFeatureComponent (atomOwner ⟨7339,by decide⟩) 131 (⟨1781,2700,by decide,by decide⟩ : ℚ) (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7339_0_0v (by simp) n7339_0_0t3
private theorem n7339_0_0j5 : SpanFeatureComponent (atomOwner ⟨7339,by decide⟩) 131 (⟨1781,2700,by decide,by decide⟩ : ℚ) (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7339_0_0v (by simp) n7339_0_0t5
private theorem n7339_0_0j6 : SpanFeatureComponent (atomOwner ⟨7339,by decide⟩) 131 (⟨1781,2700,by decide,by decide⟩ : ℚ) (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7339_0_0v (fun _ => activeSpan131) n7339_0_0t6
private theorem n7339_0_0j7 : SpanFeatureComponent (atomOwner ⟨7339,by decide⟩) 131 (⟨1781,2700,by decide,by decide⟩ : ℚ) (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7339_0_0v (by simp) n7339_0_0t7
private theorem n7339_0_0j8 : SpanFeatureComponent (atomOwner ⟨7339,by decide⟩) 131 (⟨1781,2700,by decide,by decide⟩ : ℚ) (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7339_0_0v (by simp) n7339_0_0t8
private theorem n7339_0_0j9 : SpanFeatureComponent (atomOwner ⟨7339,by decide⟩) 131 (⟨1781,2700,by decide,by decide⟩ : ℚ) (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7339_0_0v (by simp) n7339_0_0t9
private theorem n7339_0_0j4 : SpanFeatureComponent (atomOwner ⟨7339,by decide⟩) 131 (⟨1781,2700,by decide,by decide⟩ : ℚ) (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7339_valid endpointValue7340_valid endpointPass7339_4
private theorem n7339_0_0j10 : SpanFeatureComponent (atomOwner ⟨7339,by decide⟩) 131 (⟨1781,2700,by decide,by decide⟩ : ℚ) (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7339_valid endpointValue7340_valid endpointPass7339_10
theorem atomReplay7339 : Numerics.SpanFeatureBounds (atomOwner ⟨7339,by decide⟩) (atomSpan ⟨7339,by decide⟩) (atomLeft ⟨7339,by decide⟩) (atomRight ⟨7339,by decide⟩) := by
  have hs : atomSpan ⟨7339,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7339,by decide⟩ = (⟨1781,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7339,by decide⟩ = (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7339_0_0j0
  · exact n7339_0_0j1
  · exact n7339_0_0j2
  · exact n7339_0_0j3
  · exact n7339_0_0j4
  · exact n7339_0_0j5
  · exact n7339_0_0j6
  · exact n7339_0_0j7
  · exact n7339_0_0j8
  · exact n7339_0_0j9
  · exact n7339_0_0j10
private theorem n7340_0_0j0 : SpanFeatureComponent (atomOwner ⟨7340,by decide⟩) 131 (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) (⟨138336621,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7340_0_0v (by simp) n7340_0_0t0
private theorem n7340_0_0j1 : SpanFeatureComponent (atomOwner ⟨7340,by decide⟩) 131 (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) (⟨138336621,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7340_0_0v (by simp) n7340_0_0t1
private theorem n7340_0_0j2 : SpanFeatureComponent (atomOwner ⟨7340,by decide⟩) 131 (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) (⟨138336621,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7340_0_0v (by simp) n7340_0_0t2
private theorem n7340_0_0j3 : SpanFeatureComponent (atomOwner ⟨7340,by decide⟩) 131 (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) (⟨138336621,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7340_0_0v (by simp) n7340_0_0t3
private theorem n7340_0_0j5 : SpanFeatureComponent (atomOwner ⟨7340,by decide⟩) 131 (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) (⟨138336621,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7340_0_0v (by simp) n7340_0_0t5
private theorem n7340_0_0j6 : SpanFeatureComponent (atomOwner ⟨7340,by decide⟩) 131 (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) (⟨138336621,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7340_0_0v (fun _ => activeSpan131) n7340_0_0t6
private theorem n7340_0_0j7 : SpanFeatureComponent (atomOwner ⟨7340,by decide⟩) 131 (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) (⟨138336621,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7340_0_0v (by simp) n7340_0_0t7
private theorem n7340_0_0j8 : SpanFeatureComponent (atomOwner ⟨7340,by decide⟩) 131 (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) (⟨138336621,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7340_0_0v (by simp) n7340_0_0t8
private theorem n7340_0_0j9 : SpanFeatureComponent (atomOwner ⟨7340,by decide⟩) 131 (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) (⟨138336621,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7340_0_0v (by simp) n7340_0_0t9
private theorem n7340_0_0j4 : SpanFeatureComponent (atomOwner ⟨7340,by decide⟩) 131 (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) (⟨138336621,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7340_valid endpointValue7341_valid endpointPass7340_4
private theorem n7340_0_0j10 : SpanFeatureComponent (atomOwner ⟨7340,by decide⟩) 131 (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) (⟨138336621,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7340_valid endpointValue7341_valid endpointPass7340_10
theorem atomReplay7340 : Numerics.SpanFeatureBounds (atomOwner ⟨7340,by decide⟩) (atomSpan ⟨7340,by decide⟩) (atomLeft ⟨7340,by decide⟩) (atomRight ⟨7340,by decide⟩) := by
  have hs : atomSpan ⟨7340,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7340,by decide⟩ = (⟨29880466687,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7340,by decide⟩ = (⟨138336621,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7340_0_0j0
  · exact n7340_0_0j1
  · exact n7340_0_0j2
  · exact n7340_0_0j3
  · exact n7340_0_0j4
  · exact n7340_0_0j5
  · exact n7340_0_0j6
  · exact n7340_0_0j7
  · exact n7340_0_0j8
  · exact n7340_0_0j9
  · exact n7340_0_0j10
private theorem n7341_0_0j0 : SpanFeatureComponent (atomOwner ⟨7341,by decide⟩) 131 (⟨138336621,209715200,by decide,by decide⟩ : ℚ) (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7341_0_0v (by simp) n7341_0_0t0
private theorem n7341_0_0j1 : SpanFeatureComponent (atomOwner ⟨7341,by decide⟩) 131 (⟨138336621,209715200,by decide,by decide⟩ : ℚ) (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7341_0_0v (by simp) n7341_0_0t1
private theorem n7341_0_0j2 : SpanFeatureComponent (atomOwner ⟨7341,by decide⟩) 131 (⟨138336621,209715200,by decide,by decide⟩ : ℚ) (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7341_0_0v (by simp) n7341_0_0t2
private theorem n7341_0_0j3 : SpanFeatureComponent (atomOwner ⟨7341,by decide⟩) 131 (⟨138336621,209715200,by decide,by decide⟩ : ℚ) (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7341_0_0v (by simp) n7341_0_0t3
private theorem n7341_0_0j5 : SpanFeatureComponent (atomOwner ⟨7341,by decide⟩) 131 (⟨138336621,209715200,by decide,by decide⟩ : ℚ) (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7341_0_0v (by simp) n7341_0_0t5
private theorem n7341_0_0j6 : SpanFeatureComponent (atomOwner ⟨7341,by decide⟩) 131 (⟨138336621,209715200,by decide,by decide⟩ : ℚ) (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7341_0_0v (fun _ => activeSpan131) n7341_0_0t6
private theorem n7341_0_0j7 : SpanFeatureComponent (atomOwner ⟨7341,by decide⟩) 131 (⟨138336621,209715200,by decide,by decide⟩ : ℚ) (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7341_0_0v (by simp) n7341_0_0t7
private theorem n7341_0_0j8 : SpanFeatureComponent (atomOwner ⟨7341,by decide⟩) 131 (⟨138336621,209715200,by decide,by decide⟩ : ℚ) (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7341_0_0v (by simp) n7341_0_0t8
private theorem n7341_0_0j9 : SpanFeatureComponent (atomOwner ⟨7341,by decide⟩) 131 (⟨138336621,209715200,by decide,by decide⟩ : ℚ) (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7341_0_0v (by simp) n7341_0_0t9
private theorem n7341_0_0j4 : SpanFeatureComponent (atomOwner ⟨7341,by decide⟩) 131 (⟨138336621,209715200,by decide,by decide⟩ : ℚ) (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7341_valid endpointValue7342_valid endpointPass7341_4
private theorem n7341_0_0j10 : SpanFeatureComponent (atomOwner ⟨7341,by decide⟩) 131 (⟨138336621,209715200,by decide,by decide⟩ : ℚ) (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7341_valid endpointValue7342_valid endpointPass7341_10
theorem atomReplay7341 : Numerics.SpanFeatureBounds (atomOwner ⟨7341,by decide⟩) (atomSpan ⟨7341,by decide⟩) (atomLeft ⟨7341,by decide⟩) (atomRight ⟨7341,by decide⟩) := by
  have hs : atomSpan ⟨7341,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7341,by decide⟩ = (⟨138336621,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7341,by decide⟩ = (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7341_0_0j0
  · exact n7341_0_0j1
  · exact n7341_0_0j2
  · exact n7341_0_0j3
  · exact n7341_0_0j4
  · exact n7341_0_0j5
  · exact n7341_0_0j6
  · exact n7341_0_0j7
  · exact n7341_0_0j8
  · exact n7341_0_0j9
  · exact n7341_0_0j10
private theorem n7342_0_0j0 : SpanFeatureComponent (atomOwner ⟨7342,by decide⟩) 131 (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) (⟨466893631,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7342_0_0v (by simp) n7342_0_0t0
private theorem n7342_0_0j1 : SpanFeatureComponent (atomOwner ⟨7342,by decide⟩) 131 (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) (⟨466893631,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7342_0_0v (by simp) n7342_0_0t1
private theorem n7342_0_0j2 : SpanFeatureComponent (atomOwner ⟨7342,by decide⟩) 131 (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) (⟨466893631,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7342_0_0v (by simp) n7342_0_0t2
private theorem n7342_0_0j3 : SpanFeatureComponent (atomOwner ⟨7342,by decide⟩) 131 (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) (⟨466893631,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7342_0_0v (by simp) n7342_0_0t3
private theorem n7342_0_0j5 : SpanFeatureComponent (atomOwner ⟨7342,by decide⟩) 131 (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) (⟨466893631,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7342_0_0v (by simp) n7342_0_0t5
private theorem n7342_0_0j6 : SpanFeatureComponent (atomOwner ⟨7342,by decide⟩) 131 (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) (⟨466893631,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7342_0_0v (fun _ => activeSpan131) n7342_0_0t6
private theorem n7342_0_0j7 : SpanFeatureComponent (atomOwner ⟨7342,by decide⟩) 131 (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) (⟨466893631,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7342_0_0v (by simp) n7342_0_0t7
private theorem n7342_0_0j8 : SpanFeatureComponent (atomOwner ⟨7342,by decide⟩) 131 (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) (⟨466893631,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7342_0_0v (by simp) n7342_0_0t8
private theorem n7342_0_0j9 : SpanFeatureComponent (atomOwner ⟨7342,by decide⟩) 131 (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) (⟨466893631,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7342_0_0v (by simp) n7342_0_0t9
private theorem n7342_0_0j4 : SpanFeatureComponent (atomOwner ⟨7342,by decide⟩) 131 (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) (⟨466893631,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7342_valid endpointValue7343_valid endpointPass7342_4
private theorem n7342_0_0j10 : SpanFeatureComponent (atomOwner ⟨7342,by decide⟩) 131 (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) (⟨466893631,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7342_valid endpointValue7343_valid endpointPass7342_10
theorem atomReplay7342 : Numerics.SpanFeatureBounds (atomOwner ⟨7342,by decide⟩) (atomSpan ⟨7342,by decide⟩) (atomLeft ⟨7342,by decide⟩) (atomRight ⟨7342,by decide⟩) := by
  have hs : atomSpan ⟨7342,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7342,by decide⟩ = (⟨29880952037,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7342,by decide⟩ = (⟨466893631,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7342_0_0j0
  · exact n7342_0_0j1
  · exact n7342_0_0j2
  · exact n7342_0_0j3
  · exact n7342_0_0j4
  · exact n7342_0_0j5
  · exact n7342_0_0j6
  · exact n7342_0_0j7
  · exact n7342_0_0j8
  · exact n7342_0_0j9
  · exact n7342_0_0j10
private theorem n7343_0_0j0 : SpanFeatureComponent (atomOwner ⟨7343,by decide⟩) 131 (⟨466893631,707788800,by decide,by decide⟩ : ℚ) (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7343_0_0v (by simp) n7343_0_0t0
private theorem n7343_0_0j1 : SpanFeatureComponent (atomOwner ⟨7343,by decide⟩) 131 (⟨466893631,707788800,by decide,by decide⟩ : ℚ) (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7343_0_0v (by simp) n7343_0_0t1
private theorem n7343_0_0j2 : SpanFeatureComponent (atomOwner ⟨7343,by decide⟩) 131 (⟨466893631,707788800,by decide,by decide⟩ : ℚ) (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7343_0_0v (by simp) n7343_0_0t2
private theorem n7343_0_0j3 : SpanFeatureComponent (atomOwner ⟨7343,by decide⟩) 131 (⟨466893631,707788800,by decide,by decide⟩ : ℚ) (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7343_0_0v (by simp) n7343_0_0t3
private theorem n7343_0_0j5 : SpanFeatureComponent (atomOwner ⟨7343,by decide⟩) 131 (⟨466893631,707788800,by decide,by decide⟩ : ℚ) (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7343_0_0v (by simp) n7343_0_0t5
private theorem n7343_0_0j6 : SpanFeatureComponent (atomOwner ⟨7343,by decide⟩) 131 (⟨466893631,707788800,by decide,by decide⟩ : ℚ) (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7343_0_0v (fun _ => activeSpan131) n7343_0_0t6
private theorem n7343_0_0j7 : SpanFeatureComponent (atomOwner ⟨7343,by decide⟩) 131 (⟨466893631,707788800,by decide,by decide⟩ : ℚ) (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7343_0_0v (by simp) n7343_0_0t7
private theorem n7343_0_0j8 : SpanFeatureComponent (atomOwner ⟨7343,by decide⟩) 131 (⟨466893631,707788800,by decide,by decide⟩ : ℚ) (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7343_0_0v (by simp) n7343_0_0t8
private theorem n7343_0_0j9 : SpanFeatureComponent (atomOwner ⟨7343,by decide⟩) 131 (⟨466893631,707788800,by decide,by decide⟩ : ℚ) (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7343_0_0v (by simp) n7343_0_0t9
private theorem n7343_0_0j4 : SpanFeatureComponent (atomOwner ⟨7343,by decide⟩) 131 (⟨466893631,707788800,by decide,by decide⟩ : ℚ) (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7343_valid endpointValue7344_valid endpointPass7343_4
private theorem n7343_0_0j10 : SpanFeatureComponent (atomOwner ⟨7343,by decide⟩) 131 (⟨466893631,707788800,by decide,by decide⟩ : ℚ) (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7343_valid endpointValue7344_valid endpointPass7343_10
theorem atomReplay7343 : Numerics.SpanFeatureBounds (atomOwner ⟨7343,by decide⟩) (atomSpan ⟨7343,by decide⟩) (atomLeft ⟨7343,by decide⟩) (atomRight ⟨7343,by decide⟩) := by
  have hs : atomSpan ⟨7343,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7343,by decide⟩ = (⟨466893631,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7343,by decide⟩ = (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7343_0_0j0
  · exact n7343_0_0j1
  · exact n7343_0_0j2
  · exact n7343_0_0j3
  · exact n7343_0_0j4
  · exact n7343_0_0j5
  · exact n7343_0_0j6
  · exact n7343_0_0j7
  · exact n7343_0_0j8
  · exact n7343_0_0j9
  · exact n7343_0_0j10
private theorem n7344_0_0j0 : SpanFeatureComponent (atomOwner ⟨7344,by decide⟩) 131 (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) (⟨2161613,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7344_0_0v (by simp) n7344_0_0t0
private theorem n7344_0_0j1 : SpanFeatureComponent (atomOwner ⟨7344,by decide⟩) 131 (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) (⟨2161613,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7344_0_0v (by simp) n7344_0_0t1
private theorem n7344_0_0j2 : SpanFeatureComponent (atomOwner ⟨7344,by decide⟩) 131 (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) (⟨2161613,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7344_0_0v (by simp) n7344_0_0t2
private theorem n7344_0_0j3 : SpanFeatureComponent (atomOwner ⟨7344,by decide⟩) 131 (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) (⟨2161613,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7344_0_0v (by simp) n7344_0_0t3
private theorem n7344_0_0j5 : SpanFeatureComponent (atomOwner ⟨7344,by decide⟩) 131 (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) (⟨2161613,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7344_0_0v (by simp) n7344_0_0t5
private theorem n7344_0_0j6 : SpanFeatureComponent (atomOwner ⟨7344,by decide⟩) 131 (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) (⟨2161613,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7344_0_0v (fun _ => activeSpan131) n7344_0_0t6
private theorem n7344_0_0j7 : SpanFeatureComponent (atomOwner ⟨7344,by decide⟩) 131 (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) (⟨2161613,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7344_0_0v (by simp) n7344_0_0t7
private theorem n7344_0_0j8 : SpanFeatureComponent (atomOwner ⟨7344,by decide⟩) 131 (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) (⟨2161613,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7344_0_0v (by simp) n7344_0_0t8
private theorem n7344_0_0j9 : SpanFeatureComponent (atomOwner ⟨7344,by decide⟩) 131 (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) (⟨2161613,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7344_0_0v (by simp) n7344_0_0t9
private theorem n7344_0_0j4 : SpanFeatureComponent (atomOwner ⟨7344,by decide⟩) 131 (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) (⟨2161613,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7344_valid endpointValue7345_valid endpointPass7344_4
private theorem n7344_0_0j10 : SpanFeatureComponent (atomOwner ⟨7344,by decide⟩) 131 (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) (⟨2161613,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7344_valid endpointValue7345_valid endpointPass7344_10
theorem atomReplay7344 : Numerics.SpanFeatureBounds (atomOwner ⟨7344,by decide⟩) (atomSpan ⟨7344,by decide⟩) (atomLeft ⟨7344,by decide⟩) (atomRight ⟨7344,by decide⟩) := by
  have hs : atomSpan ⟨7344,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7344,by decide⟩ = (⟨3735208549,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7344,by decide⟩ = (⟨2161613,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7344_0_0j0
  · exact n7344_0_0j1
  · exact n7344_0_0j2
  · exact n7344_0_0j3
  · exact n7344_0_0j4
  · exact n7344_0_0j5
  · exact n7344_0_0j6
  · exact n7344_0_0j7
  · exact n7344_0_0j8
  · exact n7344_0_0j9
  · exact n7344_0_0j10
private theorem n7345_0_0j0 : SpanFeatureComponent (atomOwner ⟨7345,by decide⟩) 131 (⟨2161613,3276800,by decide,by decide⟩ : ℚ) (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7345_0_0v (by simp) n7345_0_0t0
private theorem n7345_0_0j1 : SpanFeatureComponent (atomOwner ⟨7345,by decide⟩) 131 (⟨2161613,3276800,by decide,by decide⟩ : ℚ) (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7345_0_0v (by simp) n7345_0_0t1
private theorem n7345_0_0j2 : SpanFeatureComponent (atomOwner ⟨7345,by decide⟩) 131 (⟨2161613,3276800,by decide,by decide⟩ : ℚ) (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7345_0_0v (by simp) n7345_0_0t2
private theorem n7345_0_0j3 : SpanFeatureComponent (atomOwner ⟨7345,by decide⟩) 131 (⟨2161613,3276800,by decide,by decide⟩ : ℚ) (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7345_0_0v (by simp) n7345_0_0t3
private theorem n7345_0_0j5 : SpanFeatureComponent (atomOwner ⟨7345,by decide⟩) 131 (⟨2161613,3276800,by decide,by decide⟩ : ℚ) (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7345_0_0v (by simp) n7345_0_0t5
private theorem n7345_0_0j6 : SpanFeatureComponent (atomOwner ⟨7345,by decide⟩) 131 (⟨2161613,3276800,by decide,by decide⟩ : ℚ) (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7345_0_0v (fun _ => activeSpan131) n7345_0_0t6
private theorem n7345_0_0j7 : SpanFeatureComponent (atomOwner ⟨7345,by decide⟩) 131 (⟨2161613,3276800,by decide,by decide⟩ : ℚ) (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7345_0_0v (by simp) n7345_0_0t7
private theorem n7345_0_0j8 : SpanFeatureComponent (atomOwner ⟨7345,by decide⟩) 131 (⟨2161613,3276800,by decide,by decide⟩ : ℚ) (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7345_0_0v (by simp) n7345_0_0t8
private theorem n7345_0_0j9 : SpanFeatureComponent (atomOwner ⟨7345,by decide⟩) 131 (⟨2161613,3276800,by decide,by decide⟩ : ℚ) (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7345_0_0v (by simp) n7345_0_0t9
private theorem n7345_0_0j4 : SpanFeatureComponent (atomOwner ⟨7345,by decide⟩) 131 (⟨2161613,3276800,by decide,by decide⟩ : ℚ) (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7345_valid endpointValue7346_valid endpointPass7345_4
private theorem n7345_0_0j10 : SpanFeatureComponent (atomOwner ⟨7345,by decide⟩) 131 (⟨2161613,3276800,by decide,by decide⟩ : ℚ) (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7345_valid endpointValue7346_valid endpointPass7345_10
theorem atomReplay7345 : Numerics.SpanFeatureBounds (atomOwner ⟨7345,by decide⟩) (atomSpan ⟨7345,by decide⟩) (atomLeft ⟨7345,by decide⟩) (atomRight ⟨7345,by decide⟩) := by
  have hs : atomSpan ⟨7345,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7345,by decide⟩ = (⟨2161613,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7345,by decide⟩ = (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7345_0_0j0
  · exact n7345_0_0j1
  · exact n7345_0_0j2
  · exact n7345_0_0j3
  · exact n7345_0_0j4
  · exact n7345_0_0j5
  · exact n7345_0_0j6
  · exact n7345_0_0j7
  · exact n7345_0_0j8
  · exact n7345_0_0j9
  · exact n7345_0_0j10
private theorem n7346_0_0j0 : SpanFeatureComponent (atomOwner ⟨7346,by decide⟩) 131 (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) (⟨466922789,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7346_0_0v (by simp) n7346_0_0t0
private theorem n7346_0_0j1 : SpanFeatureComponent (atomOwner ⟨7346,by decide⟩) 131 (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) (⟨466922789,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7346_0_0v (by simp) n7346_0_0t1
private theorem n7346_0_0j2 : SpanFeatureComponent (atomOwner ⟨7346,by decide⟩) 131 (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) (⟨466922789,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7346_0_0v (by simp) n7346_0_0t2
private theorem n7346_0_0j3 : SpanFeatureComponent (atomOwner ⟨7346,by decide⟩) 131 (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) (⟨466922789,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7346_0_0v (by simp) n7346_0_0t3
private theorem n7346_0_0j5 : SpanFeatureComponent (atomOwner ⟨7346,by decide⟩) 131 (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) (⟨466922789,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7346_0_0v (by simp) n7346_0_0t5
private theorem n7346_0_0j6 : SpanFeatureComponent (atomOwner ⟨7346,by decide⟩) 131 (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) (⟨466922789,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7346_0_0v (fun _ => activeSpan131) n7346_0_0t6
private theorem n7346_0_0j7 : SpanFeatureComponent (atomOwner ⟨7346,by decide⟩) 131 (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) (⟨466922789,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7346_0_0v (by simp) n7346_0_0t7
private theorem n7346_0_0j8 : SpanFeatureComponent (atomOwner ⟨7346,by decide⟩) 131 (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) (⟨466922789,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7346_0_0v (by simp) n7346_0_0t8
private theorem n7346_0_0j9 : SpanFeatureComponent (atomOwner ⟨7346,by decide⟩) 131 (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) (⟨466922789,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7346_0_0v (by simp) n7346_0_0t9
private theorem n7346_0_0j4 : SpanFeatureComponent (atomOwner ⟨7346,by decide⟩) 131 (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) (⟨466922789,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7346_valid endpointValue7347_valid endpointPass7346_4
private theorem n7346_0_0j10 : SpanFeatureComponent (atomOwner ⟨7346,by decide⟩) 131 (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) (⟨466922789,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7346_valid endpointValue7347_valid endpointPass7346_10
theorem atomReplay7346 : Numerics.SpanFeatureBounds (atomOwner ⟨7346,by decide⟩) (atomSpan ⟨7346,by decide⟩) (atomLeft ⟨7346,by decide⟩) (atomRight ⟨7346,by decide⟩) := by
  have hs : atomSpan ⟨7346,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7346,by decide⟩ = (⟨3735325187,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7346,by decide⟩ = (⟨466922789,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7346_0_0j0
  · exact n7346_0_0j1
  · exact n7346_0_0j2
  · exact n7346_0_0j3
  · exact n7346_0_0j4
  · exact n7346_0_0j5
  · exact n7346_0_0j6
  · exact n7346_0_0j7
  · exact n7346_0_0j8
  · exact n7346_0_0j9
  · exact n7346_0_0j10
private theorem n7347_0_0j0 : SpanFeatureComponent (atomOwner ⟨7347,by decide⟩) 131 (⟨466922789,707788800,by decide,by decide⟩ : ℚ) (⟨138349579,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7347_0_0v (by simp) n7347_0_0t0
private theorem n7347_0_0j1 : SpanFeatureComponent (atomOwner ⟨7347,by decide⟩) 131 (⟨466922789,707788800,by decide,by decide⟩ : ℚ) (⟨138349579,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7347_0_0v (by simp) n7347_0_0t1
private theorem n7347_0_0j2 : SpanFeatureComponent (atomOwner ⟨7347,by decide⟩) 131 (⟨466922789,707788800,by decide,by decide⟩ : ℚ) (⟨138349579,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7347_0_0v (by simp) n7347_0_0t2
private theorem n7347_0_0j3 : SpanFeatureComponent (atomOwner ⟨7347,by decide⟩) 131 (⟨466922789,707788800,by decide,by decide⟩ : ℚ) (⟨138349579,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7347_0_0v (by simp) n7347_0_0t3
private theorem n7347_0_0j5 : SpanFeatureComponent (atomOwner ⟨7347,by decide⟩) 131 (⟨466922789,707788800,by decide,by decide⟩ : ℚ) (⟨138349579,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7347_0_0v (by simp) n7347_0_0t5
private theorem n7347_0_0j6 : SpanFeatureComponent (atomOwner ⟨7347,by decide⟩) 131 (⟨466922789,707788800,by decide,by decide⟩ : ℚ) (⟨138349579,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7347_0_0v (fun _ => activeSpan131) n7347_0_0t6
private theorem n7347_0_0j7 : SpanFeatureComponent (atomOwner ⟨7347,by decide⟩) 131 (⟨466922789,707788800,by decide,by decide⟩ : ℚ) (⟨138349579,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7347_0_0v (by simp) n7347_0_0t7
private theorem n7347_0_0j8 : SpanFeatureComponent (atomOwner ⟨7347,by decide⟩) 131 (⟨466922789,707788800,by decide,by decide⟩ : ℚ) (⟨138349579,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7347_0_0v (by simp) n7347_0_0t8
private theorem n7347_0_0j9 : SpanFeatureComponent (atomOwner ⟨7347,by decide⟩) 131 (⟨466922789,707788800,by decide,by decide⟩ : ℚ) (⟨138349579,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7347_0_0v (by simp) n7347_0_0t9
private theorem n7347_0_0j4 : SpanFeatureComponent (atomOwner ⟨7347,by decide⟩) 131 (⟨466922789,707788800,by decide,by decide⟩ : ℚ) (⟨138349579,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7347_valid endpointValue7348_valid endpointPass7347_4
private theorem n7347_0_0j10 : SpanFeatureComponent (atomOwner ⟨7347,by decide⟩) 131 (⟨466922789,707788800,by decide,by decide⟩ : ℚ) (⟨138349579,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7347_valid endpointValue7348_valid endpointPass7347_10
theorem atomReplay7347 : Numerics.SpanFeatureBounds (atomOwner ⟨7347,by decide⟩) (atomSpan ⟨7347,by decide⟩) (atomLeft ⟨7347,by decide⟩) (atomRight ⟨7347,by decide⟩) := by
  have hs : atomSpan ⟨7347,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7347,by decide⟩ = (⟨466922789,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7347,by decide⟩ = (⟨138349579,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7347_0_0j0
  · exact n7347_0_0j1
  · exact n7347_0_0j2
  · exact n7347_0_0j3
  · exact n7347_0_0j4
  · exact n7347_0_0j5
  · exact n7347_0_0j6
  · exact n7347_0_0j7
  · exact n7347_0_0j8
  · exact n7347_0_0j9
  · exact n7347_0_0j10
private theorem n7348_0_0j0 : SpanFeatureComponent (atomOwner ⟨7348,by decide⟩) 131 (⟨138349579,209715200,by decide,by decide⟩ : ℚ) (⟨7295887,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7348_0_0v (by simp) n7348_0_0t0
private theorem n7348_0_0j1 : SpanFeatureComponent (atomOwner ⟨7348,by decide⟩) 131 (⟨138349579,209715200,by decide,by decide⟩ : ℚ) (⟨7295887,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7348_0_0v (by simp) n7348_0_0t1
private theorem n7348_0_0j2 : SpanFeatureComponent (atomOwner ⟨7348,by decide⟩) 131 (⟨138349579,209715200,by decide,by decide⟩ : ℚ) (⟨7295887,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7348_0_0v (by simp) n7348_0_0t2
private theorem n7348_0_0j3 : SpanFeatureComponent (atomOwner ⟨7348,by decide⟩) 131 (⟨138349579,209715200,by decide,by decide⟩ : ℚ) (⟨7295887,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7348_0_0v (by simp) n7348_0_0t3
private theorem n7348_0_0j5 : SpanFeatureComponent (atomOwner ⟨7348,by decide⟩) 131 (⟨138349579,209715200,by decide,by decide⟩ : ℚ) (⟨7295887,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7348_0_0v (by simp) n7348_0_0t5
private theorem n7348_0_0j6 : SpanFeatureComponent (atomOwner ⟨7348,by decide⟩) 131 (⟨138349579,209715200,by decide,by decide⟩ : ℚ) (⟨7295887,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7348_0_0v (fun _ => activeSpan131) n7348_0_0t6
private theorem n7348_0_0j7 : SpanFeatureComponent (atomOwner ⟨7348,by decide⟩) 131 (⟨138349579,209715200,by decide,by decide⟩ : ℚ) (⟨7295887,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7348_0_0v (by simp) n7348_0_0t7
private theorem n7348_0_0j8 : SpanFeatureComponent (atomOwner ⟨7348,by decide⟩) 131 (⟨138349579,209715200,by decide,by decide⟩ : ℚ) (⟨7295887,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7348_0_0v (by simp) n7348_0_0t8
private theorem n7348_0_0j9 : SpanFeatureComponent (atomOwner ⟨7348,by decide⟩) 131 (⟨138349579,209715200,by decide,by decide⟩ : ℚ) (⟨7295887,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7348_0_0v (by simp) n7348_0_0t9
private theorem n7348_0_0j4 : SpanFeatureComponent (atomOwner ⟨7348,by decide⟩) 131 (⟨138349579,209715200,by decide,by decide⟩ : ℚ) (⟨7295887,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7348_valid endpointValue7349_valid endpointPass7348_4
private theorem n7348_0_0j10 : SpanFeatureComponent (atomOwner ⟨7348,by decide⟩) 131 (⟨138349579,209715200,by decide,by decide⟩ : ℚ) (⟨7295887,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7348_valid endpointValue7349_valid endpointPass7348_10
theorem atomReplay7348 : Numerics.SpanFeatureBounds (atomOwner ⟨7348,by decide⟩) (atomSpan ⟨7348,by decide⟩) (atomLeft ⟨7348,by decide⟩) (atomRight ⟨7348,by decide⟩) := by
  have hs : atomSpan ⟨7348,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7348,by decide⟩ = (⟨138349579,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7348,by decide⟩ = (⟨7295887,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7348_0_0j0
  · exact n7348_0_0j1
  · exact n7348_0_0j2
  · exact n7348_0_0j3
  · exact n7348_0_0j4
  · exact n7348_0_0j5
  · exact n7348_0_0j6
  · exact n7348_0_0j7
  · exact n7348_0_0j8
  · exact n7348_0_0j9
  · exact n7348_0_0j10
private theorem n7349_0_0j0 : SpanFeatureComponent (atomOwner ⟨7349,by decide⟩) 131 (⟨7295887,11059200,by decide,by decide⟩ : ℚ) (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7349_0_0v (by simp) n7349_0_0t0
private theorem n7349_0_0j1 : SpanFeatureComponent (atomOwner ⟨7349,by decide⟩) 131 (⟨7295887,11059200,by decide,by decide⟩ : ℚ) (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7349_0_0v (by simp) n7349_0_0t1
private theorem n7349_0_0j2 : SpanFeatureComponent (atomOwner ⟨7349,by decide⟩) 131 (⟨7295887,11059200,by decide,by decide⟩ : ℚ) (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7349_0_0v (by simp) n7349_0_0t2
private theorem n7349_0_0j3 : SpanFeatureComponent (atomOwner ⟨7349,by decide⟩) 131 (⟨7295887,11059200,by decide,by decide⟩ : ℚ) (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7349_0_0v (by simp) n7349_0_0t3
private theorem n7349_0_0j5 : SpanFeatureComponent (atomOwner ⟨7349,by decide⟩) 131 (⟨7295887,11059200,by decide,by decide⟩ : ℚ) (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7349_0_0v (by simp) n7349_0_0t5
private theorem n7349_0_0j6 : SpanFeatureComponent (atomOwner ⟨7349,by decide⟩) 131 (⟨7295887,11059200,by decide,by decide⟩ : ℚ) (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7349_0_0v (fun _ => activeSpan131) n7349_0_0t6
private theorem n7349_0_0j7 : SpanFeatureComponent (atomOwner ⟨7349,by decide⟩) 131 (⟨7295887,11059200,by decide,by decide⟩ : ℚ) (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7349_0_0v (by simp) n7349_0_0t7
private theorem n7349_0_0j8 : SpanFeatureComponent (atomOwner ⟨7349,by decide⟩) 131 (⟨7295887,11059200,by decide,by decide⟩ : ℚ) (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7349_0_0v (by simp) n7349_0_0t8
private theorem n7349_0_0j9 : SpanFeatureComponent (atomOwner ⟨7349,by decide⟩) 131 (⟨7295887,11059200,by decide,by decide⟩ : ℚ) (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7349_0_0v (by simp) n7349_0_0t9
private theorem n7349_0_0j4 : SpanFeatureComponent (atomOwner ⟨7349,by decide⟩) 131 (⟨7295887,11059200,by decide,by decide⟩ : ℚ) (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7349_valid endpointValue7350_valid endpointPass7349_4
private theorem n7349_0_0j10 : SpanFeatureComponent (atomOwner ⟨7349,by decide⟩) 131 (⟨7295887,11059200,by decide,by decide⟩ : ℚ) (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7349_valid endpointValue7350_valid endpointPass7349_10
theorem atomReplay7349 : Numerics.SpanFeatureBounds (atomOwner ⟨7349,by decide⟩) (atomSpan ⟨7349,by decide⟩) (atomLeft ⟨7349,by decide⟩) (atomRight ⟨7349,by decide⟩) := by
  have hs : atomSpan ⟨7349,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7349,by decide⟩ = (⟨7295887,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7349,by decide⟩ = (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7349_0_0j0
  · exact n7349_0_0j1
  · exact n7349_0_0j2
  · exact n7349_0_0j3
  · exact n7349_0_0j4
  · exact n7349_0_0j5
  · exact n7349_0_0j6
  · exact n7349_0_0j7
  · exact n7349_0_0j8
  · exact n7349_0_0j9
  · exact n7349_0_0j10
private theorem n7350_0_0j0 : SpanFeatureComponent (atomOwner ⟨7350,by decide⟩) 131 (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) (⟨17294457,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7350_0_0v (by simp) n7350_0_0t0
private theorem n7350_0_0j1 : SpanFeatureComponent (atomOwner ⟨7350,by decide⟩) 131 (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) (⟨17294457,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7350_0_0v (by simp) n7350_0_0t1
private theorem n7350_0_0j2 : SpanFeatureComponent (atomOwner ⟨7350,by decide⟩) 131 (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) (⟨17294457,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7350_0_0v (by simp) n7350_0_0t2
private theorem n7350_0_0j3 : SpanFeatureComponent (atomOwner ⟨7350,by decide⟩) 131 (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) (⟨17294457,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7350_0_0v (by simp) n7350_0_0t3
private theorem n7350_0_0j5 : SpanFeatureComponent (atomOwner ⟨7350,by decide⟩) 131 (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) (⟨17294457,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7350_0_0v (by simp) n7350_0_0t5
private theorem n7350_0_0j6 : SpanFeatureComponent (atomOwner ⟨7350,by decide⟩) 131 (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) (⟨17294457,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7350_0_0v (fun _ => activeSpan131) n7350_0_0t6
private theorem n7350_0_0j7 : SpanFeatureComponent (atomOwner ⟨7350,by decide⟩) 131 (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) (⟨17294457,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7350_0_0v (by simp) n7350_0_0t7
private theorem n7350_0_0j8 : SpanFeatureComponent (atomOwner ⟨7350,by decide⟩) 131 (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) (⟨17294457,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7350_0_0v (by simp) n7350_0_0t8
private theorem n7350_0_0j9 : SpanFeatureComponent (atomOwner ⟨7350,by decide⟩) 131 (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) (⟨17294457,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7350_0_0v (by simp) n7350_0_0t9
private theorem n7350_0_0j4 : SpanFeatureComponent (atomOwner ⟨7350,by decide⟩) 131 (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) (⟨17294457,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7350_valid endpointValue7351_valid endpointPass7350_4
private theorem n7350_0_0j10 : SpanFeatureComponent (atomOwner ⟨7350,by decide⟩) 131 (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) (⟨17294457,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7350_valid endpointValue7351_valid endpointPass7350_10
theorem atomReplay7350 : Numerics.SpanFeatureBounds (atomOwner ⟨7350,by decide⟩) (atomSpan ⟨7350,by decide⟩) (atomLeft ⟨7350,by decide⟩) (atomRight ⟨7350,by decide⟩) := by
  have hs : atomSpan ⟨7350,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7350,by decide⟩ = (⟨3735548839,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7350,by decide⟩ = (⟨17294457,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7350_0_0j0
  · exact n7350_0_0j1
  · exact n7350_0_0j2
  · exact n7350_0_0j3
  · exact n7350_0_0j4
  · exact n7350_0_0j5
  · exact n7350_0_0j6
  · exact n7350_0_0j7
  · exact n7350_0_0j8
  · exact n7350_0_0j9
  · exact n7350_0_0j10
private theorem n7351_0_0j0 : SpanFeatureComponent (atomOwner ⟨7351,by decide⟩) 131 (⟨17294457,26214400,by decide,by decide⟩ : ℚ) (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7351_0_0v (by simp) n7351_0_0t0
private theorem n7351_0_0j1 : SpanFeatureComponent (atomOwner ⟨7351,by decide⟩) 131 (⟨17294457,26214400,by decide,by decide⟩ : ℚ) (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7351_0_0v (by simp) n7351_0_0t1
private theorem n7351_0_0j2 : SpanFeatureComponent (atomOwner ⟨7351,by decide⟩) 131 (⟨17294457,26214400,by decide,by decide⟩ : ℚ) (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7351_0_0v (by simp) n7351_0_0t2
private theorem n7351_0_0j3 : SpanFeatureComponent (atomOwner ⟨7351,by decide⟩) 131 (⟨17294457,26214400,by decide,by decide⟩ : ℚ) (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7351_0_0v (by simp) n7351_0_0t3
private theorem n7351_0_0j5 : SpanFeatureComponent (atomOwner ⟨7351,by decide⟩) 131 (⟨17294457,26214400,by decide,by decide⟩ : ℚ) (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7351_0_0v (by simp) n7351_0_0t5
private theorem n7351_0_0j6 : SpanFeatureComponent (atomOwner ⟨7351,by decide⟩) 131 (⟨17294457,26214400,by decide,by decide⟩ : ℚ) (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7351_0_0v (fun _ => activeSpan131) n7351_0_0t6
private theorem n7351_0_0j7 : SpanFeatureComponent (atomOwner ⟨7351,by decide⟩) 131 (⟨17294457,26214400,by decide,by decide⟩ : ℚ) (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7351_0_0v (by simp) n7351_0_0t7
private theorem n7351_0_0j8 : SpanFeatureComponent (atomOwner ⟨7351,by decide⟩) 131 (⟨17294457,26214400,by decide,by decide⟩ : ℚ) (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7351_0_0v (by simp) n7351_0_0t8
private theorem n7351_0_0j9 : SpanFeatureComponent (atomOwner ⟨7351,by decide⟩) 131 (⟨17294457,26214400,by decide,by decide⟩ : ℚ) (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7351_0_0v (by simp) n7351_0_0t9
private theorem n7351_0_0j4 : SpanFeatureComponent (atomOwner ⟨7351,by decide⟩) 131 (⟨17294457,26214400,by decide,by decide⟩ : ℚ) (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7351_valid endpointValue7352_valid endpointPass7351_4
private theorem n7351_0_0j10 : SpanFeatureComponent (atomOwner ⟨7351,by decide⟩) 131 (⟨17294457,26214400,by decide,by decide⟩ : ℚ) (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7351_valid endpointValue7352_valid endpointPass7351_10
theorem atomReplay7351 : Numerics.SpanFeatureBounds (atomOwner ⟨7351,by decide⟩) (atomSpan ⟨7351,by decide⟩) (atomLeft ⟨7351,by decide⟩) (atomRight ⟨7351,by decide⟩) := by
  have hs : atomSpan ⟨7351,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7351,by decide⟩ = (⟨17294457,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7351,by decide⟩ = (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7351_0_0j0
  · exact n7351_0_0j1
  · exact n7351_0_0j2
  · exact n7351_0_0j3
  · exact n7351_0_0j4
  · exact n7351_0_0j5
  · exact n7351_0_0j6
  · exact n7351_0_0j7
  · exact n7351_0_0j8
  · exact n7351_0_0j9
  · exact n7351_0_0j10
private theorem n7352_0_0j0 : SpanFeatureComponent (atomOwner ⟨7352,by decide⟩) 131 (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) (⟨58370437,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7352_0_0v (by simp) n7352_0_0t0
private theorem n7352_0_0j1 : SpanFeatureComponent (atomOwner ⟨7352,by decide⟩) 131 (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) (⟨58370437,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7352_0_0v (by simp) n7352_0_0t1
private theorem n7352_0_0j2 : SpanFeatureComponent (atomOwner ⟨7352,by decide⟩) 131 (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) (⟨58370437,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7352_0_0v (by simp) n7352_0_0t2
private theorem n7352_0_0j3 : SpanFeatureComponent (atomOwner ⟨7352,by decide⟩) 131 (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) (⟨58370437,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7352_0_0v (by simp) n7352_0_0t3
private theorem n7352_0_0j5 : SpanFeatureComponent (atomOwner ⟨7352,by decide⟩) 131 (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) (⟨58370437,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7352_0_0v (by simp) n7352_0_0t5
private theorem n7352_0_0j6 : SpanFeatureComponent (atomOwner ⟨7352,by decide⟩) 131 (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) (⟨58370437,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7352_0_0v (fun _ => activeSpan131) n7352_0_0t6
private theorem n7352_0_0j7 : SpanFeatureComponent (atomOwner ⟨7352,by decide⟩) 131 (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) (⟨58370437,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7352_0_0v (by simp) n7352_0_0t7
private theorem n7352_0_0j8 : SpanFeatureComponent (atomOwner ⟨7352,by decide⟩) 131 (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) (⟨58370437,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7352_0_0v (by simp) n7352_0_0t8
private theorem n7352_0_0j9 : SpanFeatureComponent (atomOwner ⟨7352,by decide⟩) 131 (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) (⟨58370437,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7352_0_0v (by simp) n7352_0_0t9
private theorem n7352_0_0j4 : SpanFeatureComponent (atomOwner ⟨7352,by decide⟩) 131 (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) (⟨58370437,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7352_valid endpointValue7353_valid endpointPass7352_4
private theorem n7352_0_0j10 : SpanFeatureComponent (atomOwner ⟨7352,by decide⟩) 131 (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) (⟨58370437,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7352_valid endpointValue7353_valid endpointPass7352_10
theorem atomReplay7352 : Numerics.SpanFeatureBounds (atomOwner ⟨7352,by decide⟩) (atomSpan ⟨7352,by decide⟩) (atomLeft ⟨7352,by decide⟩) (atomRight ⟨7352,by decide⟩) := by
  have hs : atomSpan ⟨7352,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7352,by decide⟩ = (⟨3735655757,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7352,by decide⟩ = (⟨58370437,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7352_0_0j0
  · exact n7352_0_0j1
  · exact n7352_0_0j2
  · exact n7352_0_0j3
  · exact n7352_0_0j4
  · exact n7352_0_0j5
  · exact n7352_0_0j6
  · exact n7352_0_0j7
  · exact n7352_0_0j8
  · exact n7352_0_0j9
  · exact n7352_0_0j10
private theorem n7353_0_0j0 : SpanFeatureComponent (atomOwner ⟨7353,by decide⟩) 131 (⟨58370437,88473600,by decide,by decide⟩ : ℚ) (⟨138361457,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7353_0_0v (by simp) n7353_0_0t0
private theorem n7353_0_0j1 : SpanFeatureComponent (atomOwner ⟨7353,by decide⟩) 131 (⟨58370437,88473600,by decide,by decide⟩ : ℚ) (⟨138361457,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7353_0_0v (by simp) n7353_0_0t1
private theorem n7353_0_0j2 : SpanFeatureComponent (atomOwner ⟨7353,by decide⟩) 131 (⟨58370437,88473600,by decide,by decide⟩ : ℚ) (⟨138361457,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7353_0_0v (by simp) n7353_0_0t2
private theorem n7353_0_0j3 : SpanFeatureComponent (atomOwner ⟨7353,by decide⟩) 131 (⟨58370437,88473600,by decide,by decide⟩ : ℚ) (⟨138361457,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7353_0_0v (by simp) n7353_0_0t3
private theorem n7353_0_0j5 : SpanFeatureComponent (atomOwner ⟨7353,by decide⟩) 131 (⟨58370437,88473600,by decide,by decide⟩ : ℚ) (⟨138361457,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7353_0_0v (by simp) n7353_0_0t5
private theorem n7353_0_0j6 : SpanFeatureComponent (atomOwner ⟨7353,by decide⟩) 131 (⟨58370437,88473600,by decide,by decide⟩ : ℚ) (⟨138361457,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7353_0_0v (fun _ => activeSpan131) n7353_0_0t6
private theorem n7353_0_0j7 : SpanFeatureComponent (atomOwner ⟨7353,by decide⟩) 131 (⟨58370437,88473600,by decide,by decide⟩ : ℚ) (⟨138361457,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7353_0_0v (by simp) n7353_0_0t7
private theorem n7353_0_0j8 : SpanFeatureComponent (atomOwner ⟨7353,by decide⟩) 131 (⟨58370437,88473600,by decide,by decide⟩ : ℚ) (⟨138361457,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7353_0_0v (by simp) n7353_0_0t8
private theorem n7353_0_0j9 : SpanFeatureComponent (atomOwner ⟨7353,by decide⟩) 131 (⟨58370437,88473600,by decide,by decide⟩ : ℚ) (⟨138361457,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7353_0_0v (by simp) n7353_0_0t9
private theorem n7353_0_0j4 : SpanFeatureComponent (atomOwner ⟨7353,by decide⟩) 131 (⟨58370437,88473600,by decide,by decide⟩ : ℚ) (⟨138361457,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7353_valid endpointValue7354_valid endpointPass7353_4
private theorem n7353_0_0j10 : SpanFeatureComponent (atomOwner ⟨7353,by decide⟩) 131 (⟨58370437,88473600,by decide,by decide⟩ : ℚ) (⟨138361457,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7353_valid endpointValue7354_valid endpointPass7353_10
theorem atomReplay7353 : Numerics.SpanFeatureBounds (atomOwner ⟨7353,by decide⟩) (atomSpan ⟨7353,by decide⟩) (atomLeft ⟨7353,by decide⟩) (atomRight ⟨7353,by decide⟩) := by
  have hs : atomSpan ⟨7353,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7353,by decide⟩ = (⟨58370437,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7353,by decide⟩ = (⟨138361457,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7353_0_0j0
  · exact n7353_0_0j1
  · exact n7353_0_0j2
  · exact n7353_0_0j3
  · exact n7353_0_0j4
  · exact n7353_0_0j5
  · exact n7353_0_0j6
  · exact n7353_0_0j7
  · exact n7353_0_0j8
  · exact n7353_0_0j9
  · exact n7353_0_0j10
private theorem n7354_0_0j0 : SpanFeatureComponent (atomOwner ⟨7354,by decide⟩) 131 (⟨138361457,209715200,by decide,by decide⟩ : ℚ) (⟨466976233,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7354_0_0v (by simp) n7354_0_0t0
private theorem n7354_0_0j1 : SpanFeatureComponent (atomOwner ⟨7354,by decide⟩) 131 (⟨138361457,209715200,by decide,by decide⟩ : ℚ) (⟨466976233,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7354_0_0v (by simp) n7354_0_0t1
private theorem n7354_0_0j2 : SpanFeatureComponent (atomOwner ⟨7354,by decide⟩) 131 (⟨138361457,209715200,by decide,by decide⟩ : ℚ) (⟨466976233,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7354_0_0v (by simp) n7354_0_0t2
private theorem n7354_0_0j3 : SpanFeatureComponent (atomOwner ⟨7354,by decide⟩) 131 (⟨138361457,209715200,by decide,by decide⟩ : ℚ) (⟨466976233,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7354_0_0v (by simp) n7354_0_0t3
private theorem n7354_0_0j5 : SpanFeatureComponent (atomOwner ⟨7354,by decide⟩) 131 (⟨138361457,209715200,by decide,by decide⟩ : ℚ) (⟨466976233,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7354_0_0v (by simp) n7354_0_0t5
private theorem n7354_0_0j6 : SpanFeatureComponent (atomOwner ⟨7354,by decide⟩) 131 (⟨138361457,209715200,by decide,by decide⟩ : ℚ) (⟨466976233,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7354_0_0v (fun _ => activeSpan131) n7354_0_0t6
private theorem n7354_0_0j7 : SpanFeatureComponent (atomOwner ⟨7354,by decide⟩) 131 (⟨138361457,209715200,by decide,by decide⟩ : ℚ) (⟨466976233,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7354_0_0v (by simp) n7354_0_0t7
private theorem n7354_0_0j8 : SpanFeatureComponent (atomOwner ⟨7354,by decide⟩) 131 (⟨138361457,209715200,by decide,by decide⟩ : ℚ) (⟨466976233,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7354_0_0v (by simp) n7354_0_0t8
private theorem n7354_0_0j9 : SpanFeatureComponent (atomOwner ⟨7354,by decide⟩) 131 (⟨138361457,209715200,by decide,by decide⟩ : ℚ) (⟨466976233,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7354_0_0v (by simp) n7354_0_0t9
private theorem n7354_0_0j4 : SpanFeatureComponent (atomOwner ⟨7354,by decide⟩) 131 (⟨138361457,209715200,by decide,by decide⟩ : ℚ) (⟨466976233,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7354_valid endpointValue7355_valid endpointPass7354_4
private theorem n7354_0_0j10 : SpanFeatureComponent (atomOwner ⟨7354,by decide⟩) 131 (⟨138361457,209715200,by decide,by decide⟩ : ℚ) (⟨466976233,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7354_valid endpointValue7355_valid endpointPass7354_10
theorem atomReplay7354 : Numerics.SpanFeatureBounds (atomOwner ⟨7354,by decide⟩) (atomSpan ⟨7354,by decide⟩) (atomLeft ⟨7354,by decide⟩) (atomRight ⟨7354,by decide⟩) := by
  have hs : atomSpan ⟨7354,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7354,by decide⟩ = (⟨138361457,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7354,by decide⟩ = (⟨466976233,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7354_0_0j0
  · exact n7354_0_0j1
  · exact n7354_0_0j2
  · exact n7354_0_0j3
  · exact n7354_0_0j4
  · exact n7354_0_0j5
  · exact n7354_0_0j6
  · exact n7354_0_0j7
  · exact n7354_0_0j8
  · exact n7354_0_0j9
  · exact n7354_0_0j10
private theorem n7355_0_0j0 : SpanFeatureComponent (atomOwner ⟨7355,by decide⟩) 131 (⟨466976233,707788800,by decide,by decide⟩ : ℚ) (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7355_0_0v (by simp) n7355_0_0t0
private theorem n7355_0_0j1 : SpanFeatureComponent (atomOwner ⟨7355,by decide⟩) 131 (⟨466976233,707788800,by decide,by decide⟩ : ℚ) (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7355_0_0v (by simp) n7355_0_0t1
private theorem n7355_0_0j2 : SpanFeatureComponent (atomOwner ⟨7355,by decide⟩) 131 (⟨466976233,707788800,by decide,by decide⟩ : ℚ) (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7355_0_0v (by simp) n7355_0_0t2
private theorem n7355_0_0j3 : SpanFeatureComponent (atomOwner ⟨7355,by decide⟩) 131 (⟨466976233,707788800,by decide,by decide⟩ : ℚ) (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7355_0_0v (by simp) n7355_0_0t3
private theorem n7355_0_0j5 : SpanFeatureComponent (atomOwner ⟨7355,by decide⟩) 131 (⟨466976233,707788800,by decide,by decide⟩ : ℚ) (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7355_0_0v (by simp) n7355_0_0t5
private theorem n7355_0_0j6 : SpanFeatureComponent (atomOwner ⟨7355,by decide⟩) 131 (⟨466976233,707788800,by decide,by decide⟩ : ℚ) (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7355_0_0v (fun _ => activeSpan131) n7355_0_0t6
private theorem n7355_0_0j7 : SpanFeatureComponent (atomOwner ⟨7355,by decide⟩) 131 (⟨466976233,707788800,by decide,by decide⟩ : ℚ) (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7355_0_0v (by simp) n7355_0_0t7
private theorem n7355_0_0j8 : SpanFeatureComponent (atomOwner ⟨7355,by decide⟩) 131 (⟨466976233,707788800,by decide,by decide⟩ : ℚ) (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7355_0_0v (by simp) n7355_0_0t8
private theorem n7355_0_0j9 : SpanFeatureComponent (atomOwner ⟨7355,by decide⟩) 131 (⟨466976233,707788800,by decide,by decide⟩ : ℚ) (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7355_0_0v (by simp) n7355_0_0t9
private theorem n7355_0_0j4 : SpanFeatureComponent (atomOwner ⟨7355,by decide⟩) 131 (⟨466976233,707788800,by decide,by decide⟩ : ℚ) (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7355_valid endpointValue7356_valid endpointPass7355_4
private theorem n7355_0_0j10 : SpanFeatureComponent (atomOwner ⟨7355,by decide⟩) 131 (⟨466976233,707788800,by decide,by decide⟩ : ℚ) (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7355_valid endpointValue7356_valid endpointPass7355_10
theorem atomReplay7355 : Numerics.SpanFeatureBounds (atomOwner ⟨7355,by decide⟩) (atomSpan ⟨7355,by decide⟩) (atomLeft ⟨7355,by decide⟩) (atomRight ⟨7355,by decide⟩) := by
  have hs : atomSpan ⟨7355,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7355,by decide⟩ = (⟨466976233,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7355,by decide⟩ = (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7355_0_0j0
  · exact n7355_0_0j1
  · exact n7355_0_0j2
  · exact n7355_0_0j3
  · exact n7355_0_0j4
  · exact n7355_0_0j5
  · exact n7355_0_0j6
  · exact n7355_0_0j7
  · exact n7355_0_0j8
  · exact n7355_0_0j9
  · exact n7355_0_0j10
private theorem n7356_0_0j0 : SpanFeatureComponent (atomOwner ⟨7356,by decide⟩) 131 (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) (⟨33781,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7356_0_0v (by simp) n7356_0_0t0
private theorem n7356_0_0j1 : SpanFeatureComponent (atomOwner ⟨7356,by decide⟩) 131 (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) (⟨33781,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7356_0_0v (by simp) n7356_0_0t1
private theorem n7356_0_0j2 : SpanFeatureComponent (atomOwner ⟨7356,by decide⟩) 131 (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) (⟨33781,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7356_0_0v (by simp) n7356_0_0t2
private theorem n7356_0_0j3 : SpanFeatureComponent (atomOwner ⟨7356,by decide⟩) 131 (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) (⟨33781,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7356_0_0v (by simp) n7356_0_0t3
private theorem n7356_0_0j5 : SpanFeatureComponent (atomOwner ⟨7356,by decide⟩) 131 (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) (⟨33781,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7356_0_0v (by simp) n7356_0_0t5
private theorem n7356_0_0j6 : SpanFeatureComponent (atomOwner ⟨7356,by decide⟩) 131 (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) (⟨33781,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7356_0_0v (fun _ => activeSpan131) n7356_0_0t6
private theorem n7356_0_0j7 : SpanFeatureComponent (atomOwner ⟨7356,by decide⟩) 131 (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) (⟨33781,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7356_0_0v (by simp) n7356_0_0t7
private theorem n7356_0_0j8 : SpanFeatureComponent (atomOwner ⟨7356,by decide⟩) 131 (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) (⟨33781,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7356_0_0v (by simp) n7356_0_0t8
private theorem n7356_0_0j9 : SpanFeatureComponent (atomOwner ⟨7356,by decide⟩) 131 (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) (⟨33781,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7356_0_0v (by simp) n7356_0_0t9
private theorem n7356_0_0j4 : SpanFeatureComponent (atomOwner ⟨7356,by decide⟩) 131 (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) (⟨33781,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7356_valid endpointValue7357_valid endpointPass7356_4
private theorem n7356_0_0j10 : SpanFeatureComponent (atomOwner ⟨7356,by decide⟩) 131 (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) (⟨33781,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7356_valid endpointValue7357_valid endpointPass7356_10
theorem atomReplay7356 : Numerics.SpanFeatureBounds (atomOwner ⟨7356,by decide⟩) (atomSpan ⟨7356,by decide⟩) (atomLeft ⟨7356,by decide⟩) (atomRight ⟨7356,by decide⟩) := by
  have hs : atomSpan ⟨7356,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7356,by decide⟩ = (⟨3735859537,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7356,by decide⟩ = (⟨33781,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7356_0_0j0
  · exact n7356_0_0j1
  · exact n7356_0_0j2
  · exact n7356_0_0j3
  · exact n7356_0_0j4
  · exact n7356_0_0j5
  · exact n7356_0_0j6
  · exact n7356_0_0j7
  · exact n7356_0_0j8
  · exact n7356_0_0j9
  · exact n7356_0_0j10
private theorem n7357_0_0j0 : SpanFeatureComponent (atomOwner ⟨7357,by decide⟩) 131 (⟨33781,51200,by decide,by decide⟩ : ℚ) (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7357_0_0v (by simp) n7357_0_0t0
private theorem n7357_0_0j1 : SpanFeatureComponent (atomOwner ⟨7357,by decide⟩) 131 (⟨33781,51200,by decide,by decide⟩ : ℚ) (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7357_0_0v (by simp) n7357_0_0t1
private theorem n7357_0_0j2 : SpanFeatureComponent (atomOwner ⟨7357,by decide⟩) 131 (⟨33781,51200,by decide,by decide⟩ : ℚ) (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7357_0_0v (by simp) n7357_0_0t2
private theorem n7357_0_0j3 : SpanFeatureComponent (atomOwner ⟨7357,by decide⟩) 131 (⟨33781,51200,by decide,by decide⟩ : ℚ) (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7357_0_0v (by simp) n7357_0_0t3
private theorem n7357_0_0j5 : SpanFeatureComponent (atomOwner ⟨7357,by decide⟩) 131 (⟨33781,51200,by decide,by decide⟩ : ℚ) (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7357_0_0v (by simp) n7357_0_0t5
private theorem n7357_0_0j6 : SpanFeatureComponent (atomOwner ⟨7357,by decide⟩) 131 (⟨33781,51200,by decide,by decide⟩ : ℚ) (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7357_0_0v (fun _ => activeSpan131) n7357_0_0t6
private theorem n7357_0_0j7 : SpanFeatureComponent (atomOwner ⟨7357,by decide⟩) 131 (⟨33781,51200,by decide,by decide⟩ : ℚ) (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7357_0_0v (by simp) n7357_0_0t7
private theorem n7357_0_0j8 : SpanFeatureComponent (atomOwner ⟨7357,by decide⟩) 131 (⟨33781,51200,by decide,by decide⟩ : ℚ) (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7357_0_0v (by simp) n7357_0_0t8
private theorem n7357_0_0j9 : SpanFeatureComponent (atomOwner ⟨7357,by decide⟩) 131 (⟨33781,51200,by decide,by decide⟩ : ℚ) (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7357_0_0v (by simp) n7357_0_0t9
private theorem n7357_0_0j4 : SpanFeatureComponent (atomOwner ⟨7357,by decide⟩) 131 (⟨33781,51200,by decide,by decide⟩ : ℚ) (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7357_valid endpointValue7358_valid endpointPass7357_4
private theorem n7357_0_0j10 : SpanFeatureComponent (atomOwner ⟨7357,by decide⟩) 131 (⟨33781,51200,by decide,by decide⟩ : ℚ) (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7357_valid endpointValue7358_valid endpointPass7357_10
theorem atomReplay7357 : Numerics.SpanFeatureBounds (atomOwner ⟨7357,by decide⟩) (atomSpan ⟨7357,by decide⟩) (atomLeft ⟨7357,by decide⟩) (atomRight ⟨7357,by decide⟩) := by
  have hs : atomSpan ⟨7357,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7357,by decide⟩ = (⟨33781,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7357,by decide⟩ = (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7357_0_0j0
  · exact n7357_0_0j1
  · exact n7357_0_0j2
  · exact n7357_0_0j3
  · exact n7357_0_0j4
  · exact n7357_0_0j5
  · exact n7357_0_0j6
  · exact n7357_0_0j7
  · exact n7357_0_0j8
  · exact n7357_0_0j9
  · exact n7357_0_0j10
private theorem n7358_0_0j0 : SpanFeatureComponent (atomOwner ⟨7358,by decide⟩) 131 (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) (⟨467000423,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7358_0_0v (by simp) n7358_0_0t0
private theorem n7358_0_0j1 : SpanFeatureComponent (atomOwner ⟨7358,by decide⟩) 131 (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) (⟨467000423,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7358_0_0v (by simp) n7358_0_0t1
private theorem n7358_0_0j2 : SpanFeatureComponent (atomOwner ⟨7358,by decide⟩) 131 (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) (⟨467000423,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7358_0_0v (by simp) n7358_0_0t2
private theorem n7358_0_0j3 : SpanFeatureComponent (atomOwner ⟨7358,by decide⟩) 131 (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) (⟨467000423,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7358_0_0v (by simp) n7358_0_0t3
private theorem n7358_0_0j5 : SpanFeatureComponent (atomOwner ⟨7358,by decide⟩) 131 (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) (⟨467000423,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7358_0_0v (by simp) n7358_0_0t5
private theorem n7358_0_0j6 : SpanFeatureComponent (atomOwner ⟨7358,by decide⟩) 131 (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) (⟨467000423,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7358_0_0v (fun _ => activeSpan131) n7358_0_0t6
private theorem n7358_0_0j7 : SpanFeatureComponent (atomOwner ⟨7358,by decide⟩) 131 (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) (⟨467000423,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7358_0_0v (by simp) n7358_0_0t7
private theorem n7358_0_0j8 : SpanFeatureComponent (atomOwner ⟨7358,by decide⟩) 131 (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) (⟨467000423,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7358_0_0v (by simp) n7358_0_0t8
private theorem n7358_0_0j9 : SpanFeatureComponent (atomOwner ⟨7358,by decide⟩) 131 (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) (⟨467000423,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7358_0_0v (by simp) n7358_0_0t9
private theorem n7358_0_0j4 : SpanFeatureComponent (atomOwner ⟨7358,by decide⟩) 131 (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) (⟨467000423,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7358_valid endpointValue7359_valid endpointPass7358_4
private theorem n7358_0_0j10 : SpanFeatureComponent (atomOwner ⟨7358,by decide⟩) 131 (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) (⟨467000423,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7358_valid endpointValue7359_valid endpointPass7358_10
theorem atomReplay7358 : Numerics.SpanFeatureBounds (atomOwner ⟨7358,by decide⟩) (atomSpan ⟨7358,by decide⟩) (atomLeft ⟨7358,by decide⟩) (atomRight ⟨7358,by decide⟩) := by
  have hs : atomSpan ⟨7358,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7358,by decide⟩ = (⟨3735956303,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7358,by decide⟩ = (⟨467000423,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7358_0_0j0
  · exact n7358_0_0j1
  · exact n7358_0_0j2
  · exact n7358_0_0j3
  · exact n7358_0_0j4
  · exact n7358_0_0j5
  · exact n7358_0_0j6
  · exact n7358_0_0j7
  · exact n7358_0_0j8
  · exact n7358_0_0j9
  · exact n7358_0_0j10
private theorem n7359_0_0j0 : SpanFeatureComponent (atomOwner ⟨7359,by decide⟩) 131 (⟨467000423,707788800,by decide,by decide⟩ : ℚ) (⟨138372207,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7359_0_0v (by simp) n7359_0_0t0
private theorem n7359_0_0j1 : SpanFeatureComponent (atomOwner ⟨7359,by decide⟩) 131 (⟨467000423,707788800,by decide,by decide⟩ : ℚ) (⟨138372207,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7359_0_0v (by simp) n7359_0_0t1
private theorem n7359_0_0j2 : SpanFeatureComponent (atomOwner ⟨7359,by decide⟩) 131 (⟨467000423,707788800,by decide,by decide⟩ : ℚ) (⟨138372207,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7359_0_0v (by simp) n7359_0_0t2
private theorem n7359_0_0j3 : SpanFeatureComponent (atomOwner ⟨7359,by decide⟩) 131 (⟨467000423,707788800,by decide,by decide⟩ : ℚ) (⟨138372207,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7359_0_0v (by simp) n7359_0_0t3
private theorem n7359_0_0j5 : SpanFeatureComponent (atomOwner ⟨7359,by decide⟩) 131 (⟨467000423,707788800,by decide,by decide⟩ : ℚ) (⟨138372207,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7359_0_0v (by simp) n7359_0_0t5
private theorem n7359_0_0j6 : SpanFeatureComponent (atomOwner ⟨7359,by decide⟩) 131 (⟨467000423,707788800,by decide,by decide⟩ : ℚ) (⟨138372207,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7359_0_0v (fun _ => activeSpan131) n7359_0_0t6
private theorem n7359_0_0j7 : SpanFeatureComponent (atomOwner ⟨7359,by decide⟩) 131 (⟨467000423,707788800,by decide,by decide⟩ : ℚ) (⟨138372207,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7359_0_0v (by simp) n7359_0_0t7
private theorem n7359_0_0j8 : SpanFeatureComponent (atomOwner ⟨7359,by decide⟩) 131 (⟨467000423,707788800,by decide,by decide⟩ : ℚ) (⟨138372207,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7359_0_0v (by simp) n7359_0_0t8
private theorem n7359_0_0j9 : SpanFeatureComponent (atomOwner ⟨7359,by decide⟩) 131 (⟨467000423,707788800,by decide,by decide⟩ : ℚ) (⟨138372207,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7359_0_0v (by simp) n7359_0_0t9
private theorem n7359_0_0j4 : SpanFeatureComponent (atomOwner ⟨7359,by decide⟩) 131 (⟨467000423,707788800,by decide,by decide⟩ : ℚ) (⟨138372207,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7359_valid endpointValue7360_valid endpointPass7359_4
private theorem n7359_0_0j10 : SpanFeatureComponent (atomOwner ⟨7359,by decide⟩) 131 (⟨467000423,707788800,by decide,by decide⟩ : ℚ) (⟨138372207,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7359_valid endpointValue7360_valid endpointPass7359_10
theorem atomReplay7359 : Numerics.SpanFeatureBounds (atomOwner ⟨7359,by decide⟩) (atomSpan ⟨7359,by decide⟩) (atomLeft ⟨7359,by decide⟩) (atomRight ⟨7359,by decide⟩) := by
  have hs : atomSpan ⟨7359,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7359,by decide⟩ = (⟨467000423,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7359,by decide⟩ = (⟨138372207,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7359_0_0j0
  · exact n7359_0_0j1
  · exact n7359_0_0j2
  · exact n7359_0_0j3
  · exact n7359_0_0j4
  · exact n7359_0_0j5
  · exact n7359_0_0j6
  · exact n7359_0_0j7
  · exact n7359_0_0j8
  · exact n7359_0_0j9
  · exact n7359_0_0j10

theorem replayPart229 : CoversIndices AtomReplayed 7328 7360 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7328 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7328
  · intro h
    exact atomReplay7329
  · intro h
    exact atomReplay7330
  · intro h
    exact atomReplay7331
  · intro h
    exact atomReplay7332
  · intro h
    exact atomReplay7333
  · intro h
    exact atomReplay7334
  · intro h
    exact atomReplay7335
  · intro h
    exact atomReplay7336
  · intro h
    exact atomReplay7337
  · intro h
    exact atomReplay7338
  · intro h
    exact atomReplay7339
  · intro h
    exact atomReplay7340
  · intro h
    exact atomReplay7341
  · intro h
    exact atomReplay7342
  · intro h
    exact atomReplay7343
  · intro h
    exact atomReplay7344
  · intro h
    exact atomReplay7345
  · intro h
    exact atomReplay7346
  · intro h
    exact atomReplay7347
  · intro h
    exact atomReplay7348
  · intro h
    exact atomReplay7349
  · intro h
    exact atomReplay7350
  · intro h
    exact atomReplay7351
  · intro h
    exact atomReplay7352
  · intro h
    exact atomReplay7353
  · intro h
    exact atomReplay7354
  · intro h
    exact atomReplay7355
  · intro h
    exact atomReplay7356
  · intro h
    exact atomReplay7357
  · intro h
    exact atomReplay7358
  · intro h
    exact atomReplay7359
end Frankl.CertificateFeature
