import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part217
import Frankl.CertificateFeatureReplay.Part215
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6944_0_0j0 : SpanFeatureComponent (atomOwner ⟨6944,by decide⟩) 131 (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) (⟨137617287,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6944_0_0v (by simp) n6944_0_0t0
private theorem n6944_0_0j1 : SpanFeatureComponent (atomOwner ⟨6944,by decide⟩) 131 (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) (⟨137617287,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6944_0_0v (by simp) n6944_0_0t1
private theorem n6944_0_0j2 : SpanFeatureComponent (atomOwner ⟨6944,by decide⟩) 131 (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) (⟨137617287,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6944_0_0v (by simp) n6944_0_0t2
private theorem n6944_0_0j3 : SpanFeatureComponent (atomOwner ⟨6944,by decide⟩) 131 (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) (⟨137617287,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6944_0_0v (by simp) n6944_0_0t3
private theorem n6944_0_0j5 : SpanFeatureComponent (atomOwner ⟨6944,by decide⟩) 131 (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) (⟨137617287,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6944_0_0v (by simp) n6944_0_0t5
private theorem n6944_0_0j6 : SpanFeatureComponent (atomOwner ⟨6944,by decide⟩) 131 (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) (⟨137617287,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6944_0_0v (fun _ => activeSpan131) n6944_0_0t6
private theorem n6944_0_0j7 : SpanFeatureComponent (atomOwner ⟨6944,by decide⟩) 131 (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) (⟨137617287,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6944_0_0v (by simp) n6944_0_0t7
private theorem n6944_0_0j8 : SpanFeatureComponent (atomOwner ⟨6944,by decide⟩) 131 (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) (⟨137617287,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6944_0_0v (by simp) n6944_0_0t8
private theorem n6944_0_0j9 : SpanFeatureComponent (atomOwner ⟨6944,by decide⟩) 131 (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) (⟨137617287,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6944_0_0v (by simp) n6944_0_0t9
private theorem n6944_0_0j4 : SpanFeatureComponent (atomOwner ⟨6944,by decide⟩) 131 (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) (⟨137617287,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6944_valid endpointValue6945_valid endpointPass6944_4
private theorem n6944_0_0j10 : SpanFeatureComponent (atomOwner ⟨6944,by decide⟩) 131 (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) (⟨137617287,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6944_valid endpointValue6945_valid endpointPass6944_10
theorem atomReplay6944 : Numerics.SpanFeatureBounds (atomOwner ⟨6944,by decide⟩) (atomSpan ⟨6944,by decide⟩) (atomLeft ⟨6944,by decide⟩) (atomRight ⟨6944,by decide⟩) := by
  have hs : atomSpan ⟨6944,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6944,by decide⟩ = (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6944,by decide⟩ = (⟨137617287,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6944_0_0j0
  · exact n6944_0_0j1
  · exact n6944_0_0j2
  · exact n6944_0_0j3
  · exact n6944_0_0j4
  · exact n6944_0_0j5
  · exact n6944_0_0j6
  · exact n6944_0_0j7
  · exact n6944_0_0j8
  · exact n6944_0_0j9
  · exact n6944_0_0j10
private theorem n6945_0_0j0 : SpanFeatureComponent (atomOwner ⟨6945,by decide⟩) 131 (⟨137617287,209715200,by decide,by decide⟩ : ℚ) (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6945_0_0v (by simp) n6945_0_0t0
private theorem n6945_0_0j1 : SpanFeatureComponent (atomOwner ⟨6945,by decide⟩) 131 (⟨137617287,209715200,by decide,by decide⟩ : ℚ) (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6945_0_0v (by simp) n6945_0_0t1
private theorem n6945_0_0j2 : SpanFeatureComponent (atomOwner ⟨6945,by decide⟩) 131 (⟨137617287,209715200,by decide,by decide⟩ : ℚ) (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6945_0_0v (by simp) n6945_0_0t2
private theorem n6945_0_0j3 : SpanFeatureComponent (atomOwner ⟨6945,by decide⟩) 131 (⟨137617287,209715200,by decide,by decide⟩ : ℚ) (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6945_0_0v (by simp) n6945_0_0t3
private theorem n6945_0_0j5 : SpanFeatureComponent (atomOwner ⟨6945,by decide⟩) 131 (⟨137617287,209715200,by decide,by decide⟩ : ℚ) (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6945_0_0v (by simp) n6945_0_0t5
private theorem n6945_0_0j6 : SpanFeatureComponent (atomOwner ⟨6945,by decide⟩) 131 (⟨137617287,209715200,by decide,by decide⟩ : ℚ) (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6945_0_0v (fun _ => activeSpan131) n6945_0_0t6
private theorem n6945_0_0j7 : SpanFeatureComponent (atomOwner ⟨6945,by decide⟩) 131 (⟨137617287,209715200,by decide,by decide⟩ : ℚ) (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6945_0_0v (by simp) n6945_0_0t7
private theorem n6945_0_0j8 : SpanFeatureComponent (atomOwner ⟨6945,by decide⟩) 131 (⟨137617287,209715200,by decide,by decide⟩ : ℚ) (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6945_0_0v (by simp) n6945_0_0t8
private theorem n6945_0_0j9 : SpanFeatureComponent (atomOwner ⟨6945,by decide⟩) 131 (⟨137617287,209715200,by decide,by decide⟩ : ℚ) (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6945_0_0v (by simp) n6945_0_0t9
private theorem n6945_0_0j4 : SpanFeatureComponent (atomOwner ⟨6945,by decide⟩) 131 (⟨137617287,209715200,by decide,by decide⟩ : ℚ) (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6945_valid endpointValue6946_valid endpointPass6945_4
private theorem n6945_0_0j10 : SpanFeatureComponent (atomOwner ⟨6945,by decide⟩) 131 (⟨137617287,209715200,by decide,by decide⟩ : ℚ) (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6945_valid endpointValue6946_valid endpointPass6945_10
theorem atomReplay6945 : Numerics.SpanFeatureBounds (atomOwner ⟨6945,by decide⟩) (atomSpan ⟨6945,by decide⟩) (atomLeft ⟨6945,by decide⟩) (atomRight ⟨6945,by decide⟩) := by
  have hs : atomSpan ⟨6945,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6945,by decide⟩ = (⟨137617287,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6945,by decide⟩ = (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6945_0_0j0
  · exact n6945_0_0j1
  · exact n6945_0_0j2
  · exact n6945_0_0j3
  · exact n6945_0_0j4
  · exact n6945_0_0j5
  · exact n6945_0_0j6
  · exact n6945_0_0j7
  · exact n6945_0_0j8
  · exact n6945_0_0j9
  · exact n6945_0_0j10
private theorem n6946_0_0j0 : SpanFeatureComponent (atomOwner ⟨6946,by decide⟩) 131 (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) (⟨58058801,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6946_0_0v (by simp) n6946_0_0t0
private theorem n6946_0_0j1 : SpanFeatureComponent (atomOwner ⟨6946,by decide⟩) 131 (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) (⟨58058801,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6946_0_0v (by simp) n6946_0_0t1
private theorem n6946_0_0j2 : SpanFeatureComponent (atomOwner ⟨6946,by decide⟩) 131 (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) (⟨58058801,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6946_0_0v (by simp) n6946_0_0t2
private theorem n6946_0_0j3 : SpanFeatureComponent (atomOwner ⟨6946,by decide⟩) 131 (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) (⟨58058801,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6946_0_0v (by simp) n6946_0_0t3
private theorem n6946_0_0j5 : SpanFeatureComponent (atomOwner ⟨6946,by decide⟩) 131 (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) (⟨58058801,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6946_0_0v (by simp) n6946_0_0t5
private theorem n6946_0_0j6 : SpanFeatureComponent (atomOwner ⟨6946,by decide⟩) 131 (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) (⟨58058801,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6946_0_0v (fun _ => activeSpan131) n6946_0_0t6
private theorem n6946_0_0j7 : SpanFeatureComponent (atomOwner ⟨6946,by decide⟩) 131 (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) (⟨58058801,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6946_0_0v (by simp) n6946_0_0t7
private theorem n6946_0_0j8 : SpanFeatureComponent (atomOwner ⟨6946,by decide⟩) 131 (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) (⟨58058801,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6946_0_0v (by simp) n6946_0_0t8
private theorem n6946_0_0j9 : SpanFeatureComponent (atomOwner ⟨6946,by decide⟩) 131 (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) (⟨58058801,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6946_0_0v (by simp) n6946_0_0t9
private theorem n6946_0_0j4 : SpanFeatureComponent (atomOwner ⟨6946,by decide⟩) 131 (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) (⟨58058801,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6946_valid endpointValue6947_valid endpointPass6946_4
private theorem n6946_0_0j10 : SpanFeatureComponent (atomOwner ⟨6946,by decide⟩) 131 (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) (⟨58058801,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6946_valid endpointValue6947_valid endpointPass6946_10
theorem atomReplay6946 : Numerics.SpanFeatureBounds (atomOwner ⟨6946,by decide⟩) (atomSpan ⟨6946,by decide⟩) (atomLeft ⟨6946,by decide⟩) (atomRight ⟨6946,by decide⟩) := by
  have hs : atomSpan ⟨6946,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6946,by decide⟩ = (⟨29725719641,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6946,by decide⟩ = (⟨58058801,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6946_0_0j0
  · exact n6946_0_0j1
  · exact n6946_0_0j2
  · exact n6946_0_0j3
  · exact n6946_0_0j4
  · exact n6946_0_0j5
  · exact n6946_0_0j6
  · exact n6946_0_0j7
  · exact n6946_0_0j8
  · exact n6946_0_0j9
  · exact n6946_0_0j10
private theorem n6947_0_0j0 : SpanFeatureComponent (atomOwner ⟨6947,by decide⟩) 131 (⟨58058801,88473600,by decide,by decide⟩ : ℚ) (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6947_0_0v (by simp) n6947_0_0t0
private theorem n6947_0_0j1 : SpanFeatureComponent (atomOwner ⟨6947,by decide⟩) 131 (⟨58058801,88473600,by decide,by decide⟩ : ℚ) (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6947_0_0v (by simp) n6947_0_0t1
private theorem n6947_0_0j2 : SpanFeatureComponent (atomOwner ⟨6947,by decide⟩) 131 (⟨58058801,88473600,by decide,by decide⟩ : ℚ) (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6947_0_0v (by simp) n6947_0_0t2
private theorem n6947_0_0j3 : SpanFeatureComponent (atomOwner ⟨6947,by decide⟩) 131 (⟨58058801,88473600,by decide,by decide⟩ : ℚ) (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6947_0_0v (by simp) n6947_0_0t3
private theorem n6947_0_0j5 : SpanFeatureComponent (atomOwner ⟨6947,by decide⟩) 131 (⟨58058801,88473600,by decide,by decide⟩ : ℚ) (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6947_0_0v (by simp) n6947_0_0t5
private theorem n6947_0_0j6 : SpanFeatureComponent (atomOwner ⟨6947,by decide⟩) 131 (⟨58058801,88473600,by decide,by decide⟩ : ℚ) (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6947_0_0v (fun _ => activeSpan131) n6947_0_0t6
private theorem n6947_0_0j7 : SpanFeatureComponent (atomOwner ⟨6947,by decide⟩) 131 (⟨58058801,88473600,by decide,by decide⟩ : ℚ) (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6947_0_0v (by simp) n6947_0_0t7
private theorem n6947_0_0j8 : SpanFeatureComponent (atomOwner ⟨6947,by decide⟩) 131 (⟨58058801,88473600,by decide,by decide⟩ : ℚ) (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6947_0_0v (by simp) n6947_0_0t8
private theorem n6947_0_0j9 : SpanFeatureComponent (atomOwner ⟨6947,by decide⟩) 131 (⟨58058801,88473600,by decide,by decide⟩ : ℚ) (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6947_0_0v (by simp) n6947_0_0t9
private theorem n6947_0_0j4 : SpanFeatureComponent (atomOwner ⟨6947,by decide⟩) 131 (⟨58058801,88473600,by decide,by decide⟩ : ℚ) (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6947_valid endpointValue6948_valid endpointPass6947_4
private theorem n6947_0_0j10 : SpanFeatureComponent (atomOwner ⟨6947,by decide⟩) 131 (⟨58058801,88473600,by decide,by decide⟩ : ℚ) (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6947_valid endpointValue6948_valid endpointPass6947_10
theorem atomReplay6947 : Numerics.SpanFeatureBounds (atomOwner ⟨6947,by decide⟩) (atomSpan ⟨6947,by decide⟩) (atomLeft ⟨6947,by decide⟩) (atomRight ⟨6947,by decide⟩) := by
  have hs : atomSpan ⟨6947,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6947,by decide⟩ = (⟨58058801,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6947,by decide⟩ = (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6947_0_0j0
  · exact n6947_0_0j1
  · exact n6947_0_0j2
  · exact n6947_0_0j3
  · exact n6947_0_0j4
  · exact n6947_0_0j5
  · exact n6947_0_0j6
  · exact n6947_0_0j7
  · exact n6947_0_0j8
  · exact n6947_0_0j9
  · exact n6947_0_0j10
private theorem n6948_0_0j0 : SpanFeatureComponent (atomOwner ⟨6948,by decide⟩) 131 (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6948_0_0v (by simp) n6948_0_0t0
private theorem n6948_0_0j1 : SpanFeatureComponent (atomOwner ⟨6948,by decide⟩) 131 (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6948_0_0v (by simp) n6948_0_0t1
private theorem n6948_0_0j2 : SpanFeatureComponent (atomOwner ⟨6948,by decide⟩) 131 (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6948_0_0v (by simp) n6948_0_0t2
private theorem n6948_0_0j3 : SpanFeatureComponent (atomOwner ⟨6948,by decide⟩) 131 (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6948_0_0v (by simp) n6948_0_0t3
private theorem n6948_0_0j5 : SpanFeatureComponent (atomOwner ⟨6948,by decide⟩) 131 (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6948_0_0v (by simp) n6948_0_0t5
private theorem n6948_0_0j6 : SpanFeatureComponent (atomOwner ⟨6948,by decide⟩) 131 (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6948_0_0v (fun _ => activeSpan131) n6948_0_0t6
private theorem n6948_0_0j7 : SpanFeatureComponent (atomOwner ⟨6948,by decide⟩) 131 (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6948_0_0v (by simp) n6948_0_0t7
private theorem n6948_0_0j8 : SpanFeatureComponent (atomOwner ⟨6948,by decide⟩) 131 (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6948_0_0v (by simp) n6948_0_0t8
private theorem n6948_0_0j9 : SpanFeatureComponent (atomOwner ⟨6948,by decide⟩) 131 (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6948_0_0v (by simp) n6948_0_0t9
private theorem n6948_0_0j4 : SpanFeatureComponent (atomOwner ⟨6948,by decide⟩) 131 (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6948_valid endpointValue6949_valid endpointPass6948_4
private theorem n6948_0_0j10 : SpanFeatureComponent (atomOwner ⟨6948,by decide⟩) 131 (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6948_valid endpointValue6949_valid endpointPass6948_10
theorem atomReplay6948 : Numerics.SpanFeatureBounds (atomOwner ⟨6948,by decide⟩) (atomSpan ⟨6948,by decide⟩) (atomLeft ⟨6948,by decide⟩) (atomRight ⟨6948,by decide⟩) := by
  have hs : atomSpan ⟨6948,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6948,by decide⟩ = (⟨1100981237,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6948,by decide⟩ = (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6948_0_0j0
  · exact n6948_0_0j1
  · exact n6948_0_0j2
  · exact n6948_0_0j3
  · exact n6948_0_0j4
  · exact n6948_0_0j5
  · exact n6948_0_0j6
  · exact n6948_0_0j7
  · exact n6948_0_0j8
  · exact n6948_0_0j9
  · exact n6948_0_0j10
private theorem n6949_0_0j0 : SpanFeatureComponent (atomOwner ⟨6949,by decide⟩) 131 (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6949_0_0v (by simp) n6949_0_0t0
private theorem n6949_0_0j1 : SpanFeatureComponent (atomOwner ⟨6949,by decide⟩) 131 (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6949_0_0v (by simp) n6949_0_0t1
private theorem n6949_0_0j2 : SpanFeatureComponent (atomOwner ⟨6949,by decide⟩) 131 (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6949_0_0v (by simp) n6949_0_0t2
private theorem n6949_0_0j3 : SpanFeatureComponent (atomOwner ⟨6949,by decide⟩) 131 (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6949_0_0v (by simp) n6949_0_0t3
private theorem n6949_0_0j5 : SpanFeatureComponent (atomOwner ⟨6949,by decide⟩) 131 (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6949_0_0v (by simp) n6949_0_0t5
private theorem n6949_0_0j6 : SpanFeatureComponent (atomOwner ⟨6949,by decide⟩) 131 (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6949_0_0v (fun _ => activeSpan131) n6949_0_0t6
private theorem n6949_0_0j7 : SpanFeatureComponent (atomOwner ⟨6949,by decide⟩) 131 (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6949_0_0v (by simp) n6949_0_0t7
private theorem n6949_0_0j8 : SpanFeatureComponent (atomOwner ⟨6949,by decide⟩) 131 (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6949_0_0v (by simp) n6949_0_0t8
private theorem n6949_0_0j9 : SpanFeatureComponent (atomOwner ⟨6949,by decide⟩) 131 (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6949_0_0v (by simp) n6949_0_0t9
private theorem n6949_0_0j4 : SpanFeatureComponent (atomOwner ⟨6949,by decide⟩) 131 (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6949_valid endpointValue6950_valid endpointPass6949_4
private theorem n6949_0_0j10 : SpanFeatureComponent (atomOwner ⟨6949,by decide⟩) 131 (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6949_valid endpointValue6950_valid endpointPass6949_10
theorem atomReplay6949 : Numerics.SpanFeatureBounds (atomOwner ⟨6949,by decide⟩) (atomSpan ⟨6949,by decide⟩) (atomLeft ⟨6949,by decide⟩) (atomRight ⟨6949,by decide⟩) := by
  have hs : atomSpan ⟨6949,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6949,by decide⟩ = (⟨3715860187,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6949,by decide⟩ = (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6949_0_0j0
  · exact n6949_0_0j1
  · exact n6949_0_0j2
  · exact n6949_0_0j3
  · exact n6949_0_0j4
  · exact n6949_0_0j5
  · exact n6949_0_0j6
  · exact n6949_0_0j7
  · exact n6949_0_0j8
  · exact n6949_0_0j9
  · exact n6949_0_0j10
private theorem n6950_0_0j0 : SpanFeatureComponent (atomOwner ⟨6950,by decide⟩) 131 (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) (⟨17203507,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6950_0_0v (by simp) n6950_0_0t0
private theorem n6950_0_0j1 : SpanFeatureComponent (atomOwner ⟨6950,by decide⟩) 131 (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) (⟨17203507,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6950_0_0v (by simp) n6950_0_0t1
private theorem n6950_0_0j2 : SpanFeatureComponent (atomOwner ⟨6950,by decide⟩) 131 (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) (⟨17203507,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6950_0_0v (by simp) n6950_0_0t2
private theorem n6950_0_0j3 : SpanFeatureComponent (atomOwner ⟨6950,by decide⟩) 131 (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) (⟨17203507,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6950_0_0v (by simp) n6950_0_0t3
private theorem n6950_0_0j5 : SpanFeatureComponent (atomOwner ⟨6950,by decide⟩) 131 (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) (⟨17203507,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6950_0_0v (by simp) n6950_0_0t5
private theorem n6950_0_0j6 : SpanFeatureComponent (atomOwner ⟨6950,by decide⟩) 131 (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) (⟨17203507,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6950_0_0v (fun _ => activeSpan131) n6950_0_0t6
private theorem n6950_0_0j7 : SpanFeatureComponent (atomOwner ⟨6950,by decide⟩) 131 (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) (⟨17203507,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6950_0_0v (by simp) n6950_0_0t7
private theorem n6950_0_0j8 : SpanFeatureComponent (atomOwner ⟨6950,by decide⟩) 131 (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) (⟨17203507,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6950_0_0v (by simp) n6950_0_0t8
private theorem n6950_0_0j9 : SpanFeatureComponent (atomOwner ⟨6950,by decide⟩) 131 (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) (⟨17203507,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6950_0_0v (by simp) n6950_0_0t9
private theorem n6950_0_0j4 : SpanFeatureComponent (atomOwner ⟨6950,by decide⟩) 131 (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) (⟨17203507,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6950_valid endpointValue6951_valid endpointPass6950_4
private theorem n6950_0_0j10 : SpanFeatureComponent (atomOwner ⟨6950,by decide⟩) 131 (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) (⟨17203507,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6950_valid endpointValue6951_valid endpointPass6950_10
theorem atomReplay6950 : Numerics.SpanFeatureBounds (atomOwner ⟨6950,by decide⟩) (atomSpan ⟨6950,by decide⟩) (atomLeft ⟨6950,by decide⟩) (atomRight ⟨6950,by decide⟩) := by
  have hs : atomSpan ⟨6950,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6950,by decide⟩ = (⟨29727270397,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6950,by decide⟩ = (⟨17203507,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6950_0_0j0
  · exact n6950_0_0j1
  · exact n6950_0_0j2
  · exact n6950_0_0j3
  · exact n6950_0_0j4
  · exact n6950_0_0j5
  · exact n6950_0_0j6
  · exact n6950_0_0j7
  · exact n6950_0_0j8
  · exact n6950_0_0j9
  · exact n6950_0_0j10
private theorem n6951_0_0j0 : SpanFeatureComponent (atomOwner ⟨6951,by decide⟩) 131 (⟨17203507,26214400,by decide,by decide⟩ : ℚ) (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6951_0_0v (by simp) n6951_0_0t0
private theorem n6951_0_0j1 : SpanFeatureComponent (atomOwner ⟨6951,by decide⟩) 131 (⟨17203507,26214400,by decide,by decide⟩ : ℚ) (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6951_0_0v (by simp) n6951_0_0t1
private theorem n6951_0_0j2 : SpanFeatureComponent (atomOwner ⟨6951,by decide⟩) 131 (⟨17203507,26214400,by decide,by decide⟩ : ℚ) (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6951_0_0v (by simp) n6951_0_0t2
private theorem n6951_0_0j3 : SpanFeatureComponent (atomOwner ⟨6951,by decide⟩) 131 (⟨17203507,26214400,by decide,by decide⟩ : ℚ) (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6951_0_0v (by simp) n6951_0_0t3
private theorem n6951_0_0j5 : SpanFeatureComponent (atomOwner ⟨6951,by decide⟩) 131 (⟨17203507,26214400,by decide,by decide⟩ : ℚ) (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6951_0_0v (by simp) n6951_0_0t5
private theorem n6951_0_0j6 : SpanFeatureComponent (atomOwner ⟨6951,by decide⟩) 131 (⟨17203507,26214400,by decide,by decide⟩ : ℚ) (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6951_0_0v (fun _ => activeSpan131) n6951_0_0t6
private theorem n6951_0_0j7 : SpanFeatureComponent (atomOwner ⟨6951,by decide⟩) 131 (⟨17203507,26214400,by decide,by decide⟩ : ℚ) (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6951_0_0v (by simp) n6951_0_0t7
private theorem n6951_0_0j8 : SpanFeatureComponent (atomOwner ⟨6951,by decide⟩) 131 (⟨17203507,26214400,by decide,by decide⟩ : ℚ) (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6951_0_0v (by simp) n6951_0_0t8
private theorem n6951_0_0j9 : SpanFeatureComponent (atomOwner ⟨6951,by decide⟩) 131 (⟨17203507,26214400,by decide,by decide⟩ : ℚ) (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6951_0_0v (by simp) n6951_0_0t9
private theorem n6951_0_0j4 : SpanFeatureComponent (atomOwner ⟨6951,by decide⟩) 131 (⟨17203507,26214400,by decide,by decide⟩ : ℚ) (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6951_valid endpointValue6952_valid endpointPass6951_4
private theorem n6951_0_0j10 : SpanFeatureComponent (atomOwner ⟨6951,by decide⟩) 131 (⟨17203507,26214400,by decide,by decide⟩ : ℚ) (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6951_valid endpointValue6952_valid endpointPass6951_10
theorem atomReplay6951 : Numerics.SpanFeatureBounds (atomOwner ⟨6951,by decide⟩) (atomSpan ⟨6951,by decide⟩) (atomLeft ⟨6951,by decide⟩) (atomRight ⟨6951,by decide⟩) := by
  have hs : atomSpan ⟨6951,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6951,by decide⟩ = (⟨17203507,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6951,by decide⟩ = (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6951_0_0j0
  · exact n6951_0_0j1
  · exact n6951_0_0j2
  · exact n6951_0_0j3
  · exact n6951_0_0j4
  · exact n6951_0_0j5
  · exact n6951_0_0j6
  · exact n6951_0_0j7
  · exact n6951_0_0j8
  · exact n6951_0_0j9
  · exact n6951_0_0j10
private theorem n6952_0_0j0 : SpanFeatureComponent (atomOwner ⟨6952,by decide⟩) 131 (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6952_0_0v (by simp) n6952_0_0t0
private theorem n6952_0_0j1 : SpanFeatureComponent (atomOwner ⟨6952,by decide⟩) 131 (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6952_0_0v (by simp) n6952_0_0t1
private theorem n6952_0_0j2 : SpanFeatureComponent (atomOwner ⟨6952,by decide⟩) 131 (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6952_0_0v (by simp) n6952_0_0t2
private theorem n6952_0_0j3 : SpanFeatureComponent (atomOwner ⟨6952,by decide⟩) 131 (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6952_0_0v (by simp) n6952_0_0t3
private theorem n6952_0_0j5 : SpanFeatureComponent (atomOwner ⟨6952,by decide⟩) 131 (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6952_0_0v (by simp) n6952_0_0t5
private theorem n6952_0_0j6 : SpanFeatureComponent (atomOwner ⟨6952,by decide⟩) 131 (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6952_0_0v (fun _ => activeSpan131) n6952_0_0t6
private theorem n6952_0_0j7 : SpanFeatureComponent (atomOwner ⟨6952,by decide⟩) 131 (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6952_0_0v (by simp) n6952_0_0t7
private theorem n6952_0_0j8 : SpanFeatureComponent (atomOwner ⟨6952,by decide⟩) 131 (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6952_0_0v (by simp) n6952_0_0t8
private theorem n6952_0_0j9 : SpanFeatureComponent (atomOwner ⟨6952,by decide⟩) 131 (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6952_0_0v (by simp) n6952_0_0t9
private theorem n6952_0_0j4 : SpanFeatureComponent (atomOwner ⟨6952,by decide⟩) 131 (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6952_valid endpointValue6953_valid endpointPass6952_4
private theorem n6952_0_0j10 : SpanFeatureComponent (atomOwner ⟨6952,by decide⟩) 131 (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6952_valid endpointValue6953_valid endpointPass6952_10
theorem atomReplay6952 : Numerics.SpanFeatureBounds (atomOwner ⟨6952,by decide⟩) (atomSpan ⟨6952,by decide⟩) (atomLeft ⟨6952,by decide⟩) (atomRight ⟨6952,by decide⟩) := by
  have hs : atomSpan ⟨6952,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6952,by decide⟩ = (⟨29728050587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6952,by decide⟩ = (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6952_0_0j0
  · exact n6952_0_0j1
  · exact n6952_0_0j2
  · exact n6952_0_0j3
  · exact n6952_0_0j4
  · exact n6952_0_0j5
  · exact n6952_0_0j6
  · exact n6952_0_0j7
  · exact n6952_0_0j8
  · exact n6952_0_0j9
  · exact n6952_0_0j10
private theorem n6953_0_0j0 : SpanFeatureComponent (atomOwner ⟨6953,by decide⟩) 131 (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6953_0_0v (by simp) n6953_0_0t0
private theorem n6953_0_0j1 : SpanFeatureComponent (atomOwner ⟨6953,by decide⟩) 131 (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6953_0_0v (by simp) n6953_0_0t1
private theorem n6953_0_0j2 : SpanFeatureComponent (atomOwner ⟨6953,by decide⟩) 131 (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6953_0_0v (by simp) n6953_0_0t2
private theorem n6953_0_0j3 : SpanFeatureComponent (atomOwner ⟨6953,by decide⟩) 131 (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6953_0_0v (by simp) n6953_0_0t3
private theorem n6953_0_0j5 : SpanFeatureComponent (atomOwner ⟨6953,by decide⟩) 131 (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6953_0_0v (by simp) n6953_0_0t5
private theorem n6953_0_0j6 : SpanFeatureComponent (atomOwner ⟨6953,by decide⟩) 131 (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6953_0_0v (fun _ => activeSpan131) n6953_0_0t6
private theorem n6953_0_0j7 : SpanFeatureComponent (atomOwner ⟨6953,by decide⟩) 131 (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6953_0_0v (by simp) n6953_0_0t7
private theorem n6953_0_0j8 : SpanFeatureComponent (atomOwner ⟨6953,by decide⟩) 131 (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6953_0_0v (by simp) n6953_0_0t8
private theorem n6953_0_0j9 : SpanFeatureComponent (atomOwner ⟨6953,by decide⟩) 131 (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6953_0_0v (by simp) n6953_0_0t9
private theorem n6953_0_0j4 : SpanFeatureComponent (atomOwner ⟨6953,by decide⟩) 131 (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6953_valid endpointValue6954_valid endpointPass6953_4
private theorem n6953_0_0j10 : SpanFeatureComponent (atomOwner ⟨6953,by decide⟩) 131 (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6953_valid endpointValue6954_valid endpointPass6953_10
theorem atomReplay6953 : Numerics.SpanFeatureBounds (atomOwner ⟨6953,by decide⟩) (atomSpan ⟨6953,by decide⟩) (atomLeft ⟨6953,by decide⟩) (atomRight ⟨6953,by decide⟩) := by
  have hs : atomSpan ⟨6953,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6953,by decide⟩ = (⟨3716055233,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6953,by decide⟩ = (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6953_0_0j0
  · exact n6953_0_0j1
  · exact n6953_0_0j2
  · exact n6953_0_0j3
  · exact n6953_0_0j4
  · exact n6953_0_0j5
  · exact n6953_0_0j6
  · exact n6953_0_0j7
  · exact n6953_0_0j8
  · exact n6953_0_0j9
  · exact n6953_0_0j10
private theorem n6954_0_0j0 : SpanFeatureComponent (atomOwner ⟨6954,by decide⟩) 131 (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) (⟨443,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6954_0_0v (by simp) n6954_0_0t0
private theorem n6954_0_0j1 : SpanFeatureComponent (atomOwner ⟨6954,by decide⟩) 131 (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) (⟨443,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6954_0_0v (by simp) n6954_0_0t1
private theorem n6954_0_0j2 : SpanFeatureComponent (atomOwner ⟨6954,by decide⟩) 131 (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) (⟨443,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6954_0_0v (by simp) n6954_0_0t2
private theorem n6954_0_0j3 : SpanFeatureComponent (atomOwner ⟨6954,by decide⟩) 131 (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) (⟨443,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6954_0_0v (by simp) n6954_0_0t3
private theorem n6954_0_0j5 : SpanFeatureComponent (atomOwner ⟨6954,by decide⟩) 131 (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) (⟨443,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6954_0_0v (by simp) n6954_0_0t5
private theorem n6954_0_0j6 : SpanFeatureComponent (atomOwner ⟨6954,by decide⟩) 131 (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) (⟨443,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6954_0_0v (fun _ => activeSpan131) n6954_0_0t6
private theorem n6954_0_0j7 : SpanFeatureComponent (atomOwner ⟨6954,by decide⟩) 131 (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) (⟨443,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6954_0_0v (by simp) n6954_0_0t7
private theorem n6954_0_0j8 : SpanFeatureComponent (atomOwner ⟨6954,by decide⟩) 131 (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) (⟨443,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6954_0_0v (by simp) n6954_0_0t8
private theorem n6954_0_0j9 : SpanFeatureComponent (atomOwner ⟨6954,by decide⟩) 131 (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) (⟨443,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6954_0_0v (by simp) n6954_0_0t9
private theorem n6954_0_0j4 : SpanFeatureComponent (atomOwner ⟨6954,by decide⟩) 131 (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) (⟨443,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6954_valid endpointValue6955_valid endpointPass6954_4
private theorem n6954_0_0j10 : SpanFeatureComponent (atomOwner ⟨6954,by decide⟩) 131 (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) (⟨443,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6954_valid endpointValue6955_valid endpointPass6954_10
theorem atomReplay6954 : Numerics.SpanFeatureBounds (atomOwner ⟨6954,by decide⟩) (atomSpan ⟨6954,by decide⟩) (atomLeft ⟨6954,by decide⟩) (atomRight ⟨6954,by decide⟩) := by
  have hs : atomSpan ⟨6954,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6954,by decide⟩ = (⟨1101067923,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6954,by decide⟩ = (⟨443,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6954_0_0j0
  · exact n6954_0_0j1
  · exact n6954_0_0j2
  · exact n6954_0_0j3
  · exact n6954_0_0j4
  · exact n6954_0_0j5
  · exact n6954_0_0j6
  · exact n6954_0_0j7
  · exact n6954_0_0j8
  · exact n6954_0_0j9
  · exact n6954_0_0j10
private theorem n6955_0_0j0 : SpanFeatureComponent (atomOwner ⟨6955,by decide⟩) 131 (⟨443,675,by decide,by decide⟩ : ℚ) (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6955_0_0v (by simp) n6955_0_0t0
private theorem n6955_0_0j1 : SpanFeatureComponent (atomOwner ⟨6955,by decide⟩) 131 (⟨443,675,by decide,by decide⟩ : ℚ) (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6955_0_0v (by simp) n6955_0_0t1
private theorem n6955_0_0j2 : SpanFeatureComponent (atomOwner ⟨6955,by decide⟩) 131 (⟨443,675,by decide,by decide⟩ : ℚ) (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6955_0_0v (by simp) n6955_0_0t2
private theorem n6955_0_0j3 : SpanFeatureComponent (atomOwner ⟨6955,by decide⟩) 131 (⟨443,675,by decide,by decide⟩ : ℚ) (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6955_0_0v (by simp) n6955_0_0t3
private theorem n6955_0_0j5 : SpanFeatureComponent (atomOwner ⟨6955,by decide⟩) 131 (⟨443,675,by decide,by decide⟩ : ℚ) (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6955_0_0v (by simp) n6955_0_0t5
private theorem n6955_0_0j6 : SpanFeatureComponent (atomOwner ⟨6955,by decide⟩) 131 (⟨443,675,by decide,by decide⟩ : ℚ) (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6955_0_0v (fun _ => activeSpan131) n6955_0_0t6
private theorem n6955_0_0j7 : SpanFeatureComponent (atomOwner ⟨6955,by decide⟩) 131 (⟨443,675,by decide,by decide⟩ : ℚ) (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6955_0_0v (by simp) n6955_0_0t7
private theorem n6955_0_0j8 : SpanFeatureComponent (atomOwner ⟨6955,by decide⟩) 131 (⟨443,675,by decide,by decide⟩ : ℚ) (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6955_0_0v (by simp) n6955_0_0t8
private theorem n6955_0_0j9 : SpanFeatureComponent (atomOwner ⟨6955,by decide⟩) 131 (⟨443,675,by decide,by decide⟩ : ℚ) (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6955_0_0v (by simp) n6955_0_0t9
private theorem n6955_0_0j4 : SpanFeatureComponent (atomOwner ⟨6955,by decide⟩) 131 (⟨443,675,by decide,by decide⟩ : ℚ) (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6955_valid endpointValue6956_valid endpointPass6955_4
private theorem n6955_0_0j10 : SpanFeatureComponent (atomOwner ⟨6955,by decide⟩) 131 (⟨443,675,by decide,by decide⟩ : ℚ) (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6955_valid endpointValue6956_valid endpointPass6955_10
theorem atomReplay6955 : Numerics.SpanFeatureBounds (atomOwner ⟨6955,by decide⟩) (atomSpan ⟨6955,by decide⟩) (atomLeft ⟨6955,by decide⟩) (atomRight ⟨6955,by decide⟩) := by
  have hs : atomSpan ⟨6955,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6955,by decide⟩ = (⟨443,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6955,by decide⟩ = (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6955_0_0j0
  · exact n6955_0_0j1
  · exact n6955_0_0j2
  · exact n6955_0_0j3
  · exact n6955_0_0j4
  · exact n6955_0_0j5
  · exact n6955_0_0j6
  · exact n6955_0_0j7
  · exact n6955_0_0j8
  · exact n6955_0_0j9
  · exact n6955_0_0j10
private theorem n6956_0_0j0 : SpanFeatureComponent (atomOwner ⟨6956,by decide⟩) 131 (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) (⟨137638957,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6956_0_0v (by simp) n6956_0_0t0
private theorem n6956_0_0j1 : SpanFeatureComponent (atomOwner ⟨6956,by decide⟩) 131 (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) (⟨137638957,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6956_0_0v (by simp) n6956_0_0t1
private theorem n6956_0_0j2 : SpanFeatureComponent (atomOwner ⟨6956,by decide⟩) 131 (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) (⟨137638957,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6956_0_0v (by simp) n6956_0_0t2
private theorem n6956_0_0j3 : SpanFeatureComponent (atomOwner ⟨6956,by decide⟩) 131 (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) (⟨137638957,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6956_0_0v (by simp) n6956_0_0t3
private theorem n6956_0_0j5 : SpanFeatureComponent (atomOwner ⟨6956,by decide⟩) 131 (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) (⟨137638957,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6956_0_0v (by simp) n6956_0_0t5
private theorem n6956_0_0j6 : SpanFeatureComponent (atomOwner ⟨6956,by decide⟩) 131 (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) (⟨137638957,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6956_0_0v (fun _ => activeSpan131) n6956_0_0t6
private theorem n6956_0_0j7 : SpanFeatureComponent (atomOwner ⟨6956,by decide⟩) 131 (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) (⟨137638957,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6956_0_0v (by simp) n6956_0_0t7
private theorem n6956_0_0j8 : SpanFeatureComponent (atomOwner ⟨6956,by decide⟩) 131 (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) (⟨137638957,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6956_0_0v (by simp) n6956_0_0t8
private theorem n6956_0_0j9 : SpanFeatureComponent (atomOwner ⟨6956,by decide⟩) 131 (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) (⟨137638957,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6956_0_0v (by simp) n6956_0_0t9
private theorem n6956_0_0j4 : SpanFeatureComponent (atomOwner ⟨6956,by decide⟩) 131 (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) (⟨137638957,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6956_valid endpointValue6957_valid endpointPass6956_4
private theorem n6956_0_0j10 : SpanFeatureComponent (atomOwner ⟨6956,by decide⟩) 131 (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) (⟨137638957,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6956_valid endpointValue6957_valid endpointPass6956_10
theorem atomReplay6956 : Numerics.SpanFeatureBounds (atomOwner ⟨6956,by decide⟩) (atomSpan ⟨6956,by decide⟩) (atomLeft ⟨6956,by decide⟩) (atomRight ⟨6956,by decide⟩) := by
  have hs : atomSpan ⟨6956,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6956,by decide⟩ = (⟨29729620351,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6956,by decide⟩ = (⟨137638957,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6956_0_0j0
  · exact n6956_0_0j1
  · exact n6956_0_0j2
  · exact n6956_0_0j3
  · exact n6956_0_0j4
  · exact n6956_0_0j5
  · exact n6956_0_0j6
  · exact n6956_0_0j7
  · exact n6956_0_0j8
  · exact n6956_0_0j9
  · exact n6956_0_0j10
private theorem n6957_0_0j0 : SpanFeatureComponent (atomOwner ⟨6957,by decide⟩) 131 (⟨137638957,209715200,by decide,by decide⟩ : ℚ) (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6957_0_0v (by simp) n6957_0_0t0
private theorem n6957_0_0j1 : SpanFeatureComponent (atomOwner ⟨6957,by decide⟩) 131 (⟨137638957,209715200,by decide,by decide⟩ : ℚ) (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6957_0_0v (by simp) n6957_0_0t1
private theorem n6957_0_0j2 : SpanFeatureComponent (atomOwner ⟨6957,by decide⟩) 131 (⟨137638957,209715200,by decide,by decide⟩ : ℚ) (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6957_0_0v (by simp) n6957_0_0t2
private theorem n6957_0_0j3 : SpanFeatureComponent (atomOwner ⟨6957,by decide⟩) 131 (⟨137638957,209715200,by decide,by decide⟩ : ℚ) (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6957_0_0v (by simp) n6957_0_0t3
private theorem n6957_0_0j5 : SpanFeatureComponent (atomOwner ⟨6957,by decide⟩) 131 (⟨137638957,209715200,by decide,by decide⟩ : ℚ) (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6957_0_0v (by simp) n6957_0_0t5
private theorem n6957_0_0j6 : SpanFeatureComponent (atomOwner ⟨6957,by decide⟩) 131 (⟨137638957,209715200,by decide,by decide⟩ : ℚ) (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6957_0_0v (fun _ => activeSpan131) n6957_0_0t6
private theorem n6957_0_0j7 : SpanFeatureComponent (atomOwner ⟨6957,by decide⟩) 131 (⟨137638957,209715200,by decide,by decide⟩ : ℚ) (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6957_0_0v (by simp) n6957_0_0t7
private theorem n6957_0_0j8 : SpanFeatureComponent (atomOwner ⟨6957,by decide⟩) 131 (⟨137638957,209715200,by decide,by decide⟩ : ℚ) (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6957_0_0v (by simp) n6957_0_0t8
private theorem n6957_0_0j9 : SpanFeatureComponent (atomOwner ⟨6957,by decide⟩) 131 (⟨137638957,209715200,by decide,by decide⟩ : ℚ) (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6957_0_0v (by simp) n6957_0_0t9
private theorem n6957_0_0j4 : SpanFeatureComponent (atomOwner ⟨6957,by decide⟩) 131 (⟨137638957,209715200,by decide,by decide⟩ : ℚ) (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6957_valid endpointValue6958_valid endpointPass6957_4
private theorem n6957_0_0j10 : SpanFeatureComponent (atomOwner ⟨6957,by decide⟩) 131 (⟨137638957,209715200,by decide,by decide⟩ : ℚ) (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6957_valid endpointValue6958_valid endpointPass6957_10
theorem atomReplay6957 : Numerics.SpanFeatureBounds (atomOwner ⟨6957,by decide⟩) (atomSpan ⟨6957,by decide⟩) (atomLeft ⟨6957,by decide⟩) (atomRight ⟨6957,by decide⟩) := by
  have hs : atomSpan ⟨6957,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6957,by decide⟩ = (⟨137638957,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6957,by decide⟩ = (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6957_0_0j0
  · exact n6957_0_0j1
  · exact n6957_0_0j2
  · exact n6957_0_0j3
  · exact n6957_0_0j4
  · exact n6957_0_0j5
  · exact n6957_0_0j6
  · exact n6957_0_0j7
  · exact n6957_0_0j8
  · exact n6957_0_0j9
  · exact n6957_0_0j10
private theorem n6958_0_0j0 : SpanFeatureComponent (atomOwner ⟨6958,by decide⟩) 131 (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) (⟨464543839,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6958_0_0v (by simp) n6958_0_0t0
private theorem n6958_0_0j1 : SpanFeatureComponent (atomOwner ⟨6958,by decide⟩) 131 (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) (⟨464543839,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6958_0_0v (by simp) n6958_0_0t1
private theorem n6958_0_0j2 : SpanFeatureComponent (atomOwner ⟨6958,by decide⟩) 131 (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) (⟨464543839,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6958_0_0v (by simp) n6958_0_0t2
private theorem n6958_0_0j3 : SpanFeatureComponent (atomOwner ⟨6958,by decide⟩) 131 (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) (⟨464543839,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6958_0_0v (by simp) n6958_0_0t3
private theorem n6958_0_0j5 : SpanFeatureComponent (atomOwner ⟨6958,by decide⟩) 131 (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) (⟨464543839,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6958_0_0v (by simp) n6958_0_0t5
private theorem n6958_0_0j6 : SpanFeatureComponent (atomOwner ⟨6958,by decide⟩) 131 (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) (⟨464543839,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6958_0_0v (fun _ => activeSpan131) n6958_0_0t6
private theorem n6958_0_0j7 : SpanFeatureComponent (atomOwner ⟨6958,by decide⟩) 131 (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) (⟨464543839,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6958_0_0v (by simp) n6958_0_0t7
private theorem n6958_0_0j8 : SpanFeatureComponent (atomOwner ⟨6958,by decide⟩) 131 (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) (⟨464543839,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6958_0_0v (by simp) n6958_0_0t8
private theorem n6958_0_0j9 : SpanFeatureComponent (atomOwner ⟨6958,by decide⟩) 131 (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) (⟨464543839,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6958_0_0v (by simp) n6958_0_0t9
private theorem n6958_0_0j4 : SpanFeatureComponent (atomOwner ⟨6958,by decide⟩) 131 (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) (⟨464543839,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6958_valid endpointValue6959_valid endpointPass6958_4
private theorem n6958_0_0j10 : SpanFeatureComponent (atomOwner ⟨6958,by decide⟩) 131 (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) (⟨464543839,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6958_valid endpointValue6959_valid endpointPass6958_10
theorem atomReplay6958 : Numerics.SpanFeatureBounds (atomOwner ⟨6958,by decide⟩) (atomSpan ⟨6958,by decide⟩) (atomLeft ⟨6958,by decide⟩) (atomRight ⟨6958,by decide⟩) := by
  have hs : atomSpan ⟨6958,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6958,by decide⟩ = (⟨29730409829,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6958,by decide⟩ = (⟨464543839,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6958_0_0j0
  · exact n6958_0_0j1
  · exact n6958_0_0j2
  · exact n6958_0_0j3
  · exact n6958_0_0j4
  · exact n6958_0_0j5
  · exact n6958_0_0j6
  · exact n6958_0_0j7
  · exact n6958_0_0j8
  · exact n6958_0_0j9
  · exact n6958_0_0j10
private theorem n6959_0_0j0 : SpanFeatureComponent (atomOwner ⟨6959,by decide⟩) 131 (⟨464543839,707788800,by decide,by decide⟩ : ℚ) (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6959_0_0v (by simp) n6959_0_0t0
private theorem n6959_0_0j1 : SpanFeatureComponent (atomOwner ⟨6959,by decide⟩) 131 (⟨464543839,707788800,by decide,by decide⟩ : ℚ) (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6959_0_0v (by simp) n6959_0_0t1
private theorem n6959_0_0j2 : SpanFeatureComponent (atomOwner ⟨6959,by decide⟩) 131 (⟨464543839,707788800,by decide,by decide⟩ : ℚ) (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6959_0_0v (by simp) n6959_0_0t2
private theorem n6959_0_0j3 : SpanFeatureComponent (atomOwner ⟨6959,by decide⟩) 131 (⟨464543839,707788800,by decide,by decide⟩ : ℚ) (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6959_0_0v (by simp) n6959_0_0t3
private theorem n6959_0_0j5 : SpanFeatureComponent (atomOwner ⟨6959,by decide⟩) 131 (⟨464543839,707788800,by decide,by decide⟩ : ℚ) (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6959_0_0v (by simp) n6959_0_0t5
private theorem n6959_0_0j6 : SpanFeatureComponent (atomOwner ⟨6959,by decide⟩) 131 (⟨464543839,707788800,by decide,by decide⟩ : ℚ) (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6959_0_0v (fun _ => activeSpan131) n6959_0_0t6
private theorem n6959_0_0j7 : SpanFeatureComponent (atomOwner ⟨6959,by decide⟩) 131 (⟨464543839,707788800,by decide,by decide⟩ : ℚ) (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6959_0_0v (by simp) n6959_0_0t7
private theorem n6959_0_0j8 : SpanFeatureComponent (atomOwner ⟨6959,by decide⟩) 131 (⟨464543839,707788800,by decide,by decide⟩ : ℚ) (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6959_0_0v (by simp) n6959_0_0t8
private theorem n6959_0_0j9 : SpanFeatureComponent (atomOwner ⟨6959,by decide⟩) 131 (⟨464543839,707788800,by decide,by decide⟩ : ℚ) (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6959_0_0v (by simp) n6959_0_0t9
private theorem n6959_0_0j4 : SpanFeatureComponent (atomOwner ⟨6959,by decide⟩) 131 (⟨464543839,707788800,by decide,by decide⟩ : ℚ) (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6959_valid endpointValue6960_valid endpointPass6959_4
private theorem n6959_0_0j10 : SpanFeatureComponent (atomOwner ⟨6959,by decide⟩) 131 (⟨464543839,707788800,by decide,by decide⟩ : ℚ) (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6959_valid endpointValue6960_valid endpointPass6959_10
theorem atomReplay6959 : Numerics.SpanFeatureBounds (atomOwner ⟨6959,by decide⟩) (atomSpan ⟨6959,by decide⟩) (atomLeft ⟨6959,by decide⟩) (atomRight ⟨6959,by decide⟩) := by
  have hs : atomSpan ⟨6959,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6959,by decide⟩ = (⟨464543839,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6959,by decide⟩ = (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6959_0_0j0
  · exact n6959_0_0j1
  · exact n6959_0_0j2
  · exact n6959_0_0j3
  · exact n6959_0_0j4
  · exact n6959_0_0j5
  · exact n6959_0_0j6
  · exact n6959_0_0j7
  · exact n6959_0_0j8
  · exact n6959_0_0j9
  · exact n6959_0_0j10
private theorem n6960_0_0j0 : SpanFeatureComponent (atomOwner ⟨6960,by decide⟩) 131 (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6960_0_0v (by simp) n6960_0_0t0
private theorem n6960_0_0j1 : SpanFeatureComponent (atomOwner ⟨6960,by decide⟩) 131 (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6960_0_0v (by simp) n6960_0_0t1
private theorem n6960_0_0j2 : SpanFeatureComponent (atomOwner ⟨6960,by decide⟩) 131 (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6960_0_0v (by simp) n6960_0_0t2
private theorem n6960_0_0j3 : SpanFeatureComponent (atomOwner ⟨6960,by decide⟩) 131 (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6960_0_0v (by simp) n6960_0_0t3
private theorem n6960_0_0j5 : SpanFeatureComponent (atomOwner ⟨6960,by decide⟩) 131 (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6960_0_0v (by simp) n6960_0_0t5
private theorem n6960_0_0j6 : SpanFeatureComponent (atomOwner ⟨6960,by decide⟩) 131 (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6960_0_0v (fun _ => activeSpan131) n6960_0_0t6
private theorem n6960_0_0j7 : SpanFeatureComponent (atomOwner ⟨6960,by decide⟩) 131 (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6960_0_0v (by simp) n6960_0_0t7
private theorem n6960_0_0j8 : SpanFeatureComponent (atomOwner ⟨6960,by decide⟩) 131 (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6960_0_0v (by simp) n6960_0_0t8
private theorem n6960_0_0j9 : SpanFeatureComponent (atomOwner ⟨6960,by decide⟩) 131 (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6960_0_0v (by simp) n6960_0_0t9
private theorem n6960_0_0j4 : SpanFeatureComponent (atomOwner ⟨6960,by decide⟩) 131 (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6960_valid endpointValue6961_valid endpointPass6960_4
private theorem n6960_0_0j10 : SpanFeatureComponent (atomOwner ⟨6960,by decide⟩) 131 (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6960_valid endpointValue6961_valid endpointPass6960_10
theorem atomReplay6960 : Numerics.SpanFeatureBounds (atomOwner ⟨6960,by decide⟩) (atomSpan ⟨6960,by decide⟩) (atomLeft ⟨6960,by decide⟩) (atomRight ⟨6960,by decide⟩) := by
  have hs : atomSpan ⟨6960,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6960,by decide⟩ = (⟨1101155641,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6960,by decide⟩ = (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6960_0_0j0
  · exact n6960_0_0j1
  · exact n6960_0_0j2
  · exact n6960_0_0j3
  · exact n6960_0_0j4
  · exact n6960_0_0j5
  · exact n6960_0_0j6
  · exact n6960_0_0j7
  · exact n6960_0_0j8
  · exact n6960_0_0j9
  · exact n6960_0_0j10
private theorem n6961_0_0j0 : SpanFeatureComponent (atomOwner ⟨6961,by decide⟩) 131 (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6961_0_0v (by simp) n6961_0_0t0
private theorem n6961_0_0j1 : SpanFeatureComponent (atomOwner ⟨6961,by decide⟩) 131 (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6961_0_0v (by simp) n6961_0_0t1
private theorem n6961_0_0j2 : SpanFeatureComponent (atomOwner ⟨6961,by decide⟩) 131 (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6961_0_0v (by simp) n6961_0_0t2
private theorem n6961_0_0j3 : SpanFeatureComponent (atomOwner ⟨6961,by decide⟩) 131 (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6961_0_0v (by simp) n6961_0_0t3
private theorem n6961_0_0j5 : SpanFeatureComponent (atomOwner ⟨6961,by decide⟩) 131 (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6961_0_0v (by simp) n6961_0_0t5
private theorem n6961_0_0j6 : SpanFeatureComponent (atomOwner ⟨6961,by decide⟩) 131 (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6961_0_0v (fun _ => activeSpan131) n6961_0_0t6
private theorem n6961_0_0j7 : SpanFeatureComponent (atomOwner ⟨6961,by decide⟩) 131 (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6961_0_0v (by simp) n6961_0_0t7
private theorem n6961_0_0j8 : SpanFeatureComponent (atomOwner ⟨6961,by decide⟩) 131 (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6961_0_0v (by simp) n6961_0_0t8
private theorem n6961_0_0j9 : SpanFeatureComponent (atomOwner ⟨6961,by decide⟩) 131 (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6961_0_0v (by simp) n6961_0_0t9
private theorem n6961_0_0j4 : SpanFeatureComponent (atomOwner ⟨6961,by decide⟩) 131 (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6961_valid endpointValue6962_valid endpointPass6961_4
private theorem n6961_0_0j10 : SpanFeatureComponent (atomOwner ⟨6961,by decide⟩) 131 (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6961_valid endpointValue6962_valid endpointPass6961_10
theorem atomReplay6961 : Numerics.SpanFeatureBounds (atomOwner ⟨6961,by decide⟩) (atomSpan ⟨6961,by decide⟩) (atomLeft ⟨6961,by decide⟩) (atomRight ⟨6961,by decide⟩) := by
  have hs : atomSpan ⟨6961,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6961,by decide⟩ = (⟨3716449957,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6961,by decide⟩ = (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6961_0_0j0
  · exact n6961_0_0j1
  · exact n6961_0_0j2
  · exact n6961_0_0j3
  · exact n6961_0_0j4
  · exact n6961_0_0j5
  · exact n6961_0_0j6
  · exact n6961_0_0j7
  · exact n6961_0_0j8
  · exact n6961_0_0j9
  · exact n6961_0_0j10
private theorem n6962_0_0j0 : SpanFeatureComponent (atomOwner ⟨6962,by decide⟩) 131 (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) (⟨2150781,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6962_0_0v (by simp) n6962_0_0t0
private theorem n6962_0_0j1 : SpanFeatureComponent (atomOwner ⟨6962,by decide⟩) 131 (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) (⟨2150781,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6962_0_0v (by simp) n6962_0_0t1
private theorem n6962_0_0j2 : SpanFeatureComponent (atomOwner ⟨6962,by decide⟩) 131 (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) (⟨2150781,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6962_0_0v (by simp) n6962_0_0t2
private theorem n6962_0_0j3 : SpanFeatureComponent (atomOwner ⟨6962,by decide⟩) 131 (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) (⟨2150781,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6962_0_0v (by simp) n6962_0_0t3
private theorem n6962_0_0j5 : SpanFeatureComponent (atomOwner ⟨6962,by decide⟩) 131 (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) (⟨2150781,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6962_0_0v (by simp) n6962_0_0t5
private theorem n6962_0_0j6 : SpanFeatureComponent (atomOwner ⟨6962,by decide⟩) 131 (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) (⟨2150781,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6962_0_0v (fun _ => activeSpan131) n6962_0_0t6
private theorem n6962_0_0j7 : SpanFeatureComponent (atomOwner ⟨6962,by decide⟩) 131 (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) (⟨2150781,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6962_0_0v (by simp) n6962_0_0t7
private theorem n6962_0_0j8 : SpanFeatureComponent (atomOwner ⟨6962,by decide⟩) 131 (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) (⟨2150781,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6962_0_0v (by simp) n6962_0_0t8
private theorem n6962_0_0j9 : SpanFeatureComponent (atomOwner ⟨6962,by decide⟩) 131 (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) (⟨2150781,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6962_0_0v (by simp) n6962_0_0t9
private theorem n6962_0_0j4 : SpanFeatureComponent (atomOwner ⟨6962,by decide⟩) 131 (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) (⟨2150781,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6962_valid endpointValue6963_valid endpointPass6962_4
private theorem n6962_0_0j10 : SpanFeatureComponent (atomOwner ⟨6962,by decide⟩) 131 (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) (⟨2150781,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6962_valid endpointValue6963_valid endpointPass6962_10
theorem atomReplay6962 : Numerics.SpanFeatureBounds (atomOwner ⟨6962,by decide⟩) (atomSpan ⟨6962,by decide⟩) (atomLeft ⟨6962,by decide⟩) (atomRight ⟨6962,by decide⟩) := by
  have hs : atomSpan ⟨6962,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6962,by decide⟩ = (⟨29731997737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6962,by decide⟩ = (⟨2150781,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6962_0_0j0
  · exact n6962_0_0j1
  · exact n6962_0_0j2
  · exact n6962_0_0j3
  · exact n6962_0_0j4
  · exact n6962_0_0j5
  · exact n6962_0_0j6
  · exact n6962_0_0j7
  · exact n6962_0_0j8
  · exact n6962_0_0j9
  · exact n6962_0_0j10
private theorem n6963_0_0j0 : SpanFeatureComponent (atomOwner ⟨6963,by decide⟩) 131 (⟨2150781,3276800,by decide,by decide⟩ : ℚ) (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6963_0_0v (by simp) n6963_0_0t0
private theorem n6963_0_0j1 : SpanFeatureComponent (atomOwner ⟨6963,by decide⟩) 131 (⟨2150781,3276800,by decide,by decide⟩ : ℚ) (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6963_0_0v (by simp) n6963_0_0t1
private theorem n6963_0_0j2 : SpanFeatureComponent (atomOwner ⟨6963,by decide⟩) 131 (⟨2150781,3276800,by decide,by decide⟩ : ℚ) (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6963_0_0v (by simp) n6963_0_0t2
private theorem n6963_0_0j3 : SpanFeatureComponent (atomOwner ⟨6963,by decide⟩) 131 (⟨2150781,3276800,by decide,by decide⟩ : ℚ) (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6963_0_0v (by simp) n6963_0_0t3
private theorem n6963_0_0j5 : SpanFeatureComponent (atomOwner ⟨6963,by decide⟩) 131 (⟨2150781,3276800,by decide,by decide⟩ : ℚ) (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6963_0_0v (by simp) n6963_0_0t5
private theorem n6963_0_0j6 : SpanFeatureComponent (atomOwner ⟨6963,by decide⟩) 131 (⟨2150781,3276800,by decide,by decide⟩ : ℚ) (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6963_0_0v (fun _ => activeSpan131) n6963_0_0t6
private theorem n6963_0_0j7 : SpanFeatureComponent (atomOwner ⟨6963,by decide⟩) 131 (⟨2150781,3276800,by decide,by decide⟩ : ℚ) (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6963_0_0v (by simp) n6963_0_0t7
private theorem n6963_0_0j8 : SpanFeatureComponent (atomOwner ⟨6963,by decide⟩) 131 (⟨2150781,3276800,by decide,by decide⟩ : ℚ) (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6963_0_0v (by simp) n6963_0_0t8
private theorem n6963_0_0j9 : SpanFeatureComponent (atomOwner ⟨6963,by decide⟩) 131 (⟨2150781,3276800,by decide,by decide⟩ : ℚ) (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6963_0_0v (by simp) n6963_0_0t9
private theorem n6963_0_0j4 : SpanFeatureComponent (atomOwner ⟨6963,by decide⟩) 131 (⟨2150781,3276800,by decide,by decide⟩ : ℚ) (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6963_valid endpointValue6964_valid endpointPass6963_4
private theorem n6963_0_0j10 : SpanFeatureComponent (atomOwner ⟨6963,by decide⟩) 131 (⟨2150781,3276800,by decide,by decide⟩ : ℚ) (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6963_valid endpointValue6964_valid endpointPass6963_10
theorem atomReplay6963 : Numerics.SpanFeatureBounds (atomOwner ⟨6963,by decide⟩) (atomSpan ⟨6963,by decide⟩) (atomLeft ⟨6963,by decide⟩) (atomRight ⟨6963,by decide⟩) := by
  have hs : atomSpan ⟨6963,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6963,by decide⟩ = (⟨2150781,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6963,by decide⟩ = (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6963_0_0j0
  · exact n6963_0_0j1
  · exact n6963_0_0j2
  · exact n6963_0_0j3
  · exact n6963_0_0j4
  · exact n6963_0_0j5
  · exact n6963_0_0j6
  · exact n6963_0_0j7
  · exact n6963_0_0j8
  · exact n6963_0_0j9
  · exact n6963_0_0j10
private theorem n6964_0_0j0 : SpanFeatureComponent (atomOwner ⟨6964,by decide⟩) 131 (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6964_0_0v (by simp) n6964_0_0t0
private theorem n6964_0_0j1 : SpanFeatureComponent (atomOwner ⟨6964,by decide⟩) 131 (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6964_0_0v (by simp) n6964_0_0t1
private theorem n6964_0_0j2 : SpanFeatureComponent (atomOwner ⟨6964,by decide⟩) 131 (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6964_0_0v (by simp) n6964_0_0t2
private theorem n6964_0_0j3 : SpanFeatureComponent (atomOwner ⟨6964,by decide⟩) 131 (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6964_0_0v (by simp) n6964_0_0t3
private theorem n6964_0_0j5 : SpanFeatureComponent (atomOwner ⟨6964,by decide⟩) 131 (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6964_0_0v (by simp) n6964_0_0t5
private theorem n6964_0_0j6 : SpanFeatureComponent (atomOwner ⟨6964,by decide⟩) 131 (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6964_0_0v (fun _ => activeSpan131) n6964_0_0t6
private theorem n6964_0_0j7 : SpanFeatureComponent (atomOwner ⟨6964,by decide⟩) 131 (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6964_0_0v (by simp) n6964_0_0t7
private theorem n6964_0_0j8 : SpanFeatureComponent (atomOwner ⟨6964,by decide⟩) 131 (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6964_0_0v (by simp) n6964_0_0t8
private theorem n6964_0_0j9 : SpanFeatureComponent (atomOwner ⟨6964,by decide⟩) 131 (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6964_0_0v (by simp) n6964_0_0t9
private theorem n6964_0_0j4 : SpanFeatureComponent (atomOwner ⟨6964,by decide⟩) 131 (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6964_valid endpointValue6965_valid endpointPass6964_4
private theorem n6964_0_0j10 : SpanFeatureComponent (atomOwner ⟨6964,by decide⟩) 131 (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6964_valid endpointValue6965_valid endpointPass6964_10
theorem atomReplay6964 : Numerics.SpanFeatureBounds (atomOwner ⟨6964,by decide⟩) (atomSpan ⟨6964,by decide⟩) (atomLeft ⟨6964,by decide⟩) (atomRight ⟨6964,by decide⟩) := by
  have hs : atomSpan ⟨6964,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6964,by decide⟩ = (⟨29732796071,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6964,by decide⟩ = (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6964_0_0j0
  · exact n6964_0_0j1
  · exact n6964_0_0j2
  · exact n6964_0_0j3
  · exact n6964_0_0j4
  · exact n6964_0_0j5
  · exact n6964_0_0j6
  · exact n6964_0_0j7
  · exact n6964_0_0j8
  · exact n6964_0_0j9
  · exact n6964_0_0j10
private theorem n6965_0_0j0 : SpanFeatureComponent (atomOwner ⟨6965,by decide⟩) 131 (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6965_0_0v (by simp) n6965_0_0t0
private theorem n6965_0_0j1 : SpanFeatureComponent (atomOwner ⟨6965,by decide⟩) 131 (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6965_0_0v (by simp) n6965_0_0t1
private theorem n6965_0_0j2 : SpanFeatureComponent (atomOwner ⟨6965,by decide⟩) 131 (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6965_0_0v (by simp) n6965_0_0t2
private theorem n6965_0_0j3 : SpanFeatureComponent (atomOwner ⟨6965,by decide⟩) 131 (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6965_0_0v (by simp) n6965_0_0t3
private theorem n6965_0_0j5 : SpanFeatureComponent (atomOwner ⟨6965,by decide⟩) 131 (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6965_0_0v (by simp) n6965_0_0t5
private theorem n6965_0_0j6 : SpanFeatureComponent (atomOwner ⟨6965,by decide⟩) 131 (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6965_0_0v (fun _ => activeSpan131) n6965_0_0t6
private theorem n6965_0_0j7 : SpanFeatureComponent (atomOwner ⟨6965,by decide⟩) 131 (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6965_0_0v (by simp) n6965_0_0t7
private theorem n6965_0_0j8 : SpanFeatureComponent (atomOwner ⟨6965,by decide⟩) 131 (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6965_0_0v (by simp) n6965_0_0t8
private theorem n6965_0_0j9 : SpanFeatureComponent (atomOwner ⟨6965,by decide⟩) 131 (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6965_0_0v (by simp) n6965_0_0t9
private theorem n6965_0_0j4 : SpanFeatureComponent (atomOwner ⟨6965,by decide⟩) 131 (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6965_valid endpointValue6966_valid endpointPass6965_4
private theorem n6965_0_0j10 : SpanFeatureComponent (atomOwner ⟨6965,by decide⟩) 131 (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6965_valid endpointValue6966_valid endpointPass6965_10
theorem atomReplay6965 : Numerics.SpanFeatureBounds (atomOwner ⟨6965,by decide⟩) (atomSpan ⟨6965,by decide⟩) (atomLeft ⟨6965,by decide⟩) (atomRight ⟨6965,by decide⟩) := by
  have hs : atomSpan ⟨6965,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6965,by decide⟩ = (⟨3716649539,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6965,by decide⟩ = (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6965_0_0j0
  · exact n6965_0_0j1
  · exact n6965_0_0j2
  · exact n6965_0_0j3
  · exact n6965_0_0j4
  · exact n6965_0_0j5
  · exact n6965_0_0j6
  · exact n6965_0_0j7
  · exact n6965_0_0j8
  · exact n6965_0_0j9
  · exact n6965_0_0j10
private theorem n6966_0_0j0 : SpanFeatureComponent (atomOwner ⟨6966,by decide⟩) 131 (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) (⟨464593733,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6966_0_0v (by simp) n6966_0_0t0
private theorem n6966_0_0j1 : SpanFeatureComponent (atomOwner ⟨6966,by decide⟩) 131 (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) (⟨464593733,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6966_0_0v (by simp) n6966_0_0t1
private theorem n6966_0_0j2 : SpanFeatureComponent (atomOwner ⟨6966,by decide⟩) 131 (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) (⟨464593733,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6966_0_0v (by simp) n6966_0_0t2
private theorem n6966_0_0j3 : SpanFeatureComponent (atomOwner ⟨6966,by decide⟩) 131 (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) (⟨464593733,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6966_0_0v (by simp) n6966_0_0t3
private theorem n6966_0_0j5 : SpanFeatureComponent (atomOwner ⟨6966,by decide⟩) 131 (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) (⟨464593733,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6966_0_0v (by simp) n6966_0_0t5
private theorem n6966_0_0j6 : SpanFeatureComponent (atomOwner ⟨6966,by decide⟩) 131 (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) (⟨464593733,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6966_0_0v (fun _ => activeSpan131) n6966_0_0t6
private theorem n6966_0_0j7 : SpanFeatureComponent (atomOwner ⟨6966,by decide⟩) 131 (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) (⟨464593733,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6966_0_0v (by simp) n6966_0_0t7
private theorem n6966_0_0j8 : SpanFeatureComponent (atomOwner ⟨6966,by decide⟩) 131 (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) (⟨464593733,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6966_0_0v (by simp) n6966_0_0t8
private theorem n6966_0_0j9 : SpanFeatureComponent (atomOwner ⟨6966,by decide⟩) 131 (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) (⟨464593733,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6966_0_0v (by simp) n6966_0_0t9
private theorem n6966_0_0j4 : SpanFeatureComponent (atomOwner ⟨6966,by decide⟩) 131 (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) (⟨464593733,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6966_valid endpointValue6967_valid endpointPass6966_4
private theorem n6966_0_0j10 : SpanFeatureComponent (atomOwner ⟨6966,by decide⟩) 131 (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) (⟨464593733,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6966_valid endpointValue6967_valid endpointPass6966_10
theorem atomReplay6966 : Numerics.SpanFeatureBounds (atomOwner ⟨6966,by decide⟩) (atomSpan ⟨6966,by decide⟩) (atomLeft ⟨6966,by decide⟩) (atomRight ⟨6966,by decide⟩) := by
  have hs : atomSpan ⟨6966,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6966,by decide⟩ = (⟨1101244343,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6966,by decide⟩ = (⟨464593733,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6966_0_0j0
  · exact n6966_0_0j1
  · exact n6966_0_0j2
  · exact n6966_0_0j3
  · exact n6966_0_0j4
  · exact n6966_0_0j5
  · exact n6966_0_0j6
  · exact n6966_0_0j7
  · exact n6966_0_0j8
  · exact n6966_0_0j9
  · exact n6966_0_0j10
private theorem n6967_0_0j0 : SpanFeatureComponent (atomOwner ⟨6967,by decide⟩) 131 (⟨464593733,707788800,by decide,by decide⟩ : ℚ) (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6967_0_0v (by simp) n6967_0_0t0
private theorem n6967_0_0j1 : SpanFeatureComponent (atomOwner ⟨6967,by decide⟩) 131 (⟨464593733,707788800,by decide,by decide⟩ : ℚ) (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6967_0_0v (by simp) n6967_0_0t1
private theorem n6967_0_0j2 : SpanFeatureComponent (atomOwner ⟨6967,by decide⟩) 131 (⟨464593733,707788800,by decide,by decide⟩ : ℚ) (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6967_0_0v (by simp) n6967_0_0t2
private theorem n6967_0_0j3 : SpanFeatureComponent (atomOwner ⟨6967,by decide⟩) 131 (⟨464593733,707788800,by decide,by decide⟩ : ℚ) (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6967_0_0v (by simp) n6967_0_0t3
private theorem n6967_0_0j5 : SpanFeatureComponent (atomOwner ⟨6967,by decide⟩) 131 (⟨464593733,707788800,by decide,by decide⟩ : ℚ) (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6967_0_0v (by simp) n6967_0_0t5
private theorem n6967_0_0j6 : SpanFeatureComponent (atomOwner ⟨6967,by decide⟩) 131 (⟨464593733,707788800,by decide,by decide⟩ : ℚ) (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6967_0_0v (fun _ => activeSpan131) n6967_0_0t6
private theorem n6967_0_0j7 : SpanFeatureComponent (atomOwner ⟨6967,by decide⟩) 131 (⟨464593733,707788800,by decide,by decide⟩ : ℚ) (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6967_0_0v (by simp) n6967_0_0t7
private theorem n6967_0_0j8 : SpanFeatureComponent (atomOwner ⟨6967,by decide⟩) 131 (⟨464593733,707788800,by decide,by decide⟩ : ℚ) (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6967_0_0v (by simp) n6967_0_0t8
private theorem n6967_0_0j9 : SpanFeatureComponent (atomOwner ⟨6967,by decide⟩) 131 (⟨464593733,707788800,by decide,by decide⟩ : ℚ) (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6967_0_0v (by simp) n6967_0_0t9
private theorem n6967_0_0j4 : SpanFeatureComponent (atomOwner ⟨6967,by decide⟩) 131 (⟨464593733,707788800,by decide,by decide⟩ : ℚ) (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6967_valid endpointValue6968_valid endpointPass6967_4
private theorem n6967_0_0j10 : SpanFeatureComponent (atomOwner ⟨6967,by decide⟩) 131 (⟨464593733,707788800,by decide,by decide⟩ : ℚ) (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6967_valid endpointValue6968_valid endpointPass6967_10
theorem atomReplay6967 : Numerics.SpanFeatureBounds (atomOwner ⟨6967,by decide⟩) (atomSpan ⟨6967,by decide⟩) (atomLeft ⟨6967,by decide⟩) (atomRight ⟨6967,by decide⟩) := by
  have hs : atomSpan ⟨6967,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6967,by decide⟩ = (⟨464593733,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6967,by decide⟩ = (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6967_0_0j0
  · exact n6967_0_0j1
  · exact n6967_0_0j2
  · exact n6967_0_0j3
  · exact n6967_0_0j4
  · exact n6967_0_0j5
  · exact n6967_0_0j6
  · exact n6967_0_0j7
  · exact n6967_0_0j8
  · exact n6967_0_0j9
  · exact n6967_0_0j10
private theorem n6968_0_0j0 : SpanFeatureComponent (atomOwner ⟨6968,by decide⟩) 131 (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) (⟨137661131,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6968_0_0v (by simp) n6968_0_0t0
private theorem n6968_0_0j1 : SpanFeatureComponent (atomOwner ⟨6968,by decide⟩) 131 (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) (⟨137661131,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6968_0_0v (by simp) n6968_0_0t1
private theorem n6968_0_0j2 : SpanFeatureComponent (atomOwner ⟨6968,by decide⟩) 131 (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) (⟨137661131,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6968_0_0v (by simp) n6968_0_0t2
private theorem n6968_0_0j3 : SpanFeatureComponent (atomOwner ⟨6968,by decide⟩) 131 (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) (⟨137661131,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6968_0_0v (by simp) n6968_0_0t3
private theorem n6968_0_0j5 : SpanFeatureComponent (atomOwner ⟨6968,by decide⟩) 131 (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) (⟨137661131,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6968_0_0v (by simp) n6968_0_0t5
private theorem n6968_0_0j6 : SpanFeatureComponent (atomOwner ⟨6968,by decide⟩) 131 (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) (⟨137661131,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6968_0_0v (fun _ => activeSpan131) n6968_0_0t6
private theorem n6968_0_0j7 : SpanFeatureComponent (atomOwner ⟨6968,by decide⟩) 131 (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) (⟨137661131,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6968_0_0v (by simp) n6968_0_0t7
private theorem n6968_0_0j8 : SpanFeatureComponent (atomOwner ⟨6968,by decide⟩) 131 (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) (⟨137661131,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6968_0_0v (by simp) n6968_0_0t8
private theorem n6968_0_0j9 : SpanFeatureComponent (atomOwner ⟨6968,by decide⟩) 131 (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) (⟨137661131,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6968_0_0v (by simp) n6968_0_0t9
private theorem n6968_0_0j4 : SpanFeatureComponent (atomOwner ⟨6968,by decide⟩) 131 (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) (⟨137661131,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6968_valid endpointValue6969_valid endpointPass6968_4
private theorem n6968_0_0j10 : SpanFeatureComponent (atomOwner ⟨6968,by decide⟩) 131 (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) (⟨137661131,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6968_valid endpointValue6969_valid endpointPass6968_10
theorem atomReplay6968 : Numerics.SpanFeatureBounds (atomOwner ⟨6968,by decide⟩) (atomSpan ⟨6968,by decide⟩) (atomLeft ⟨6968,by decide⟩) (atomRight ⟨6968,by decide⟩) := by
  have hs : atomSpan ⟨6968,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6968,by decide⟩ = (⟨29734401259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6968,by decide⟩ = (⟨137661131,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6968_0_0j0
  · exact n6968_0_0j1
  · exact n6968_0_0j2
  · exact n6968_0_0j3
  · exact n6968_0_0j4
  · exact n6968_0_0j5
  · exact n6968_0_0j6
  · exact n6968_0_0j7
  · exact n6968_0_0j8
  · exact n6968_0_0j9
  · exact n6968_0_0j10
private theorem n6969_0_0j0 : SpanFeatureComponent (atomOwner ⟨6969,by decide⟩) 131 (⟨137661131,209715200,by decide,by decide⟩ : ℚ) (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6969_0_0v (by simp) n6969_0_0t0
private theorem n6969_0_0j1 : SpanFeatureComponent (atomOwner ⟨6969,by decide⟩) 131 (⟨137661131,209715200,by decide,by decide⟩ : ℚ) (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6969_0_0v (by simp) n6969_0_0t1
private theorem n6969_0_0j2 : SpanFeatureComponent (atomOwner ⟨6969,by decide⟩) 131 (⟨137661131,209715200,by decide,by decide⟩ : ℚ) (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6969_0_0v (by simp) n6969_0_0t2
private theorem n6969_0_0j3 : SpanFeatureComponent (atomOwner ⟨6969,by decide⟩) 131 (⟨137661131,209715200,by decide,by decide⟩ : ℚ) (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6969_0_0v (by simp) n6969_0_0t3
private theorem n6969_0_0j5 : SpanFeatureComponent (atomOwner ⟨6969,by decide⟩) 131 (⟨137661131,209715200,by decide,by decide⟩ : ℚ) (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6969_0_0v (by simp) n6969_0_0t5
private theorem n6969_0_0j6 : SpanFeatureComponent (atomOwner ⟨6969,by decide⟩) 131 (⟨137661131,209715200,by decide,by decide⟩ : ℚ) (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6969_0_0v (fun _ => activeSpan131) n6969_0_0t6
private theorem n6969_0_0j7 : SpanFeatureComponent (atomOwner ⟨6969,by decide⟩) 131 (⟨137661131,209715200,by decide,by decide⟩ : ℚ) (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6969_0_0v (by simp) n6969_0_0t7
private theorem n6969_0_0j8 : SpanFeatureComponent (atomOwner ⟨6969,by decide⟩) 131 (⟨137661131,209715200,by decide,by decide⟩ : ℚ) (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6969_0_0v (by simp) n6969_0_0t8
private theorem n6969_0_0j9 : SpanFeatureComponent (atomOwner ⟨6969,by decide⟩) 131 (⟨137661131,209715200,by decide,by decide⟩ : ℚ) (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6969_0_0v (by simp) n6969_0_0t9
private theorem n6969_0_0j4 : SpanFeatureComponent (atomOwner ⟨6969,by decide⟩) 131 (⟨137661131,209715200,by decide,by decide⟩ : ℚ) (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6969_valid endpointValue6970_valid endpointPass6969_4
private theorem n6969_0_0j10 : SpanFeatureComponent (atomOwner ⟨6969,by decide⟩) 131 (⟨137661131,209715200,by decide,by decide⟩ : ℚ) (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6969_valid endpointValue6970_valid endpointPass6969_10
theorem atomReplay6969 : Numerics.SpanFeatureBounds (atomOwner ⟨6969,by decide⟩) (atomSpan ⟨6969,by decide⟩) (atomLeft ⟨6969,by decide⟩) (atomRight ⟨6969,by decide⟩) := by
  have hs : atomSpan ⟨6969,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6969,by decide⟩ = (⟨137661131,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6969,by decide⟩ = (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6969_0_0j0
  · exact n6969_0_0j1
  · exact n6969_0_0j2
  · exact n6969_0_0j3
  · exact n6969_0_0j4
  · exact n6969_0_0j5
  · exact n6969_0_0j6
  · exact n6969_0_0j7
  · exact n6969_0_0j8
  · exact n6969_0_0j9
  · exact n6969_0_0j10
private theorem n6970_0_0j0 : SpanFeatureComponent (atomOwner ⟨6970,by decide⟩) 131 (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) (⟨7259671,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6970_0_0v (by simp) n6970_0_0t0
private theorem n6970_0_0j1 : SpanFeatureComponent (atomOwner ⟨6970,by decide⟩) 131 (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) (⟨7259671,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6970_0_0v (by simp) n6970_0_0t1
private theorem n6970_0_0j2 : SpanFeatureComponent (atomOwner ⟨6970,by decide⟩) 131 (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) (⟨7259671,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6970_0_0v (by simp) n6970_0_0t2
private theorem n6970_0_0j3 : SpanFeatureComponent (atomOwner ⟨6970,by decide⟩) 131 (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) (⟨7259671,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6970_0_0v (by simp) n6970_0_0t3
private theorem n6970_0_0j5 : SpanFeatureComponent (atomOwner ⟨6970,by decide⟩) 131 (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) (⟨7259671,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6970_0_0v (by simp) n6970_0_0t5
private theorem n6970_0_0j6 : SpanFeatureComponent (atomOwner ⟨6970,by decide⟩) 131 (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) (⟨7259671,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6970_0_0v (fun _ => activeSpan131) n6970_0_0t6
private theorem n6970_0_0j7 : SpanFeatureComponent (atomOwner ⟨6970,by decide⟩) 131 (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) (⟨7259671,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6970_0_0v (by simp) n6970_0_0t7
private theorem n6970_0_0j8 : SpanFeatureComponent (atomOwner ⟨6970,by decide⟩) 131 (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) (⟨7259671,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6970_0_0v (by simp) n6970_0_0t8
private theorem n6970_0_0j9 : SpanFeatureComponent (atomOwner ⟨6970,by decide⟩) 131 (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) (⟨7259671,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6970_0_0v (by simp) n6970_0_0t9
private theorem n6970_0_0j4 : SpanFeatureComponent (atomOwner ⟨6970,by decide⟩) 131 (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) (⟨7259671,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6970_valid endpointValue6971_valid endpointPass6970_4
private theorem n6970_0_0j10 : SpanFeatureComponent (atomOwner ⟨6970,by decide⟩) 131 (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) (⟨7259671,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6970_valid endpointValue6971_valid endpointPass6970_10
theorem atomReplay6970 : Numerics.SpanFeatureBounds (atomOwner ⟨6970,by decide⟩) (atomSpan ⟨6970,by decide⟩) (atomLeft ⟨6970,by decide⟩) (atomRight ⟨6970,by decide⟩) := by
  have hs : atomSpan ⟨6970,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6970,by decide⟩ = (⟨29735208017,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6970,by decide⟩ = (⟨7259671,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6970_0_0j0
  · exact n6970_0_0j1
  · exact n6970_0_0j2
  · exact n6970_0_0j3
  · exact n6970_0_0j4
  · exact n6970_0_0j5
  · exact n6970_0_0j6
  · exact n6970_0_0j7
  · exact n6970_0_0j8
  · exact n6970_0_0j9
  · exact n6970_0_0j10
private theorem n6971_0_0j0 : SpanFeatureComponent (atomOwner ⟨6971,by decide⟩) 131 (⟨7259671,11059200,by decide,by decide⟩ : ℚ) (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6971_0_0v (by simp) n6971_0_0t0
private theorem n6971_0_0j1 : SpanFeatureComponent (atomOwner ⟨6971,by decide⟩) 131 (⟨7259671,11059200,by decide,by decide⟩ : ℚ) (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6971_0_0v (by simp) n6971_0_0t1
private theorem n6971_0_0j2 : SpanFeatureComponent (atomOwner ⟨6971,by decide⟩) 131 (⟨7259671,11059200,by decide,by decide⟩ : ℚ) (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6971_0_0v (by simp) n6971_0_0t2
private theorem n6971_0_0j3 : SpanFeatureComponent (atomOwner ⟨6971,by decide⟩) 131 (⟨7259671,11059200,by decide,by decide⟩ : ℚ) (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6971_0_0v (by simp) n6971_0_0t3
private theorem n6971_0_0j5 : SpanFeatureComponent (atomOwner ⟨6971,by decide⟩) 131 (⟨7259671,11059200,by decide,by decide⟩ : ℚ) (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6971_0_0v (by simp) n6971_0_0t5
private theorem n6971_0_0j6 : SpanFeatureComponent (atomOwner ⟨6971,by decide⟩) 131 (⟨7259671,11059200,by decide,by decide⟩ : ℚ) (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6971_0_0v (fun _ => activeSpan131) n6971_0_0t6
private theorem n6971_0_0j7 : SpanFeatureComponent (atomOwner ⟨6971,by decide⟩) 131 (⟨7259671,11059200,by decide,by decide⟩ : ℚ) (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6971_0_0v (by simp) n6971_0_0t7
private theorem n6971_0_0j8 : SpanFeatureComponent (atomOwner ⟨6971,by decide⟩) 131 (⟨7259671,11059200,by decide,by decide⟩ : ℚ) (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6971_0_0v (by simp) n6971_0_0t8
private theorem n6971_0_0j9 : SpanFeatureComponent (atomOwner ⟨6971,by decide⟩) 131 (⟨7259671,11059200,by decide,by decide⟩ : ℚ) (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6971_0_0v (by simp) n6971_0_0t9
private theorem n6971_0_0j4 : SpanFeatureComponent (atomOwner ⟨6971,by decide⟩) 131 (⟨7259671,11059200,by decide,by decide⟩ : ℚ) (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6971_valid endpointValue6972_valid endpointPass6971_4
private theorem n6971_0_0j10 : SpanFeatureComponent (atomOwner ⟨6971,by decide⟩) 131 (⟨7259671,11059200,by decide,by decide⟩ : ℚ) (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6971_valid endpointValue6972_valid endpointPass6971_10
theorem atomReplay6971 : Numerics.SpanFeatureBounds (atomOwner ⟨6971,by decide⟩) (atomSpan ⟨6971,by decide⟩) (atomLeft ⟨6971,by decide⟩) (atomRight ⟨6971,by decide⟩) := by
  have hs : atomSpan ⟨6971,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6971,by decide⟩ = (⟨7259671,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6971,by decide⟩ = (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6971_0_0j0
  · exact n6971_0_0j1
  · exact n6971_0_0j2
  · exact n6971_0_0j3
  · exact n6971_0_0j4
  · exact n6971_0_0j5
  · exact n6971_0_0j6
  · exact n6971_0_0j7
  · exact n6971_0_0j8
  · exact n6971_0_0j9
  · exact n6971_0_0j10
private theorem n6972_0_0j0 : SpanFeatureComponent (atomOwner ⟨6972,by decide⟩) 131 (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6972_0_0v (by simp) n6972_0_0t0
private theorem n6972_0_0j1 : SpanFeatureComponent (atomOwner ⟨6972,by decide⟩) 131 (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6972_0_0v (by simp) n6972_0_0t1
private theorem n6972_0_0j2 : SpanFeatureComponent (atomOwner ⟨6972,by decide⟩) 131 (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6972_0_0v (by simp) n6972_0_0t2
private theorem n6972_0_0j3 : SpanFeatureComponent (atomOwner ⟨6972,by decide⟩) 131 (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6972_0_0v (by simp) n6972_0_0t3
private theorem n6972_0_0j5 : SpanFeatureComponent (atomOwner ⟨6972,by decide⟩) 131 (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6972_0_0v (by simp) n6972_0_0t5
private theorem n6972_0_0j6 : SpanFeatureComponent (atomOwner ⟨6972,by decide⟩) 131 (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6972_0_0v (fun _ => activeSpan131) n6972_0_0t6
private theorem n6972_0_0j7 : SpanFeatureComponent (atomOwner ⟨6972,by decide⟩) 131 (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6972_0_0v (by simp) n6972_0_0t7
private theorem n6972_0_0j8 : SpanFeatureComponent (atomOwner ⟨6972,by decide⟩) 131 (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6972_0_0v (by simp) n6972_0_0t8
private theorem n6972_0_0j9 : SpanFeatureComponent (atomOwner ⟨6972,by decide⟩) 131 (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6972_0_0v (by simp) n6972_0_0t9
private theorem n6972_0_0j4 : SpanFeatureComponent (atomOwner ⟨6972,by decide⟩) 131 (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6972_valid endpointValue6973_valid endpointPass6972_4
private theorem n6972_0_0j10 : SpanFeatureComponent (atomOwner ⟨6972,by decide⟩) 131 (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6972_valid endpointValue6973_valid endpointPass6972_10
theorem atomReplay6972 : Numerics.SpanFeatureBounds (atomOwner ⟨6972,by decide⟩) (atomSpan ⟨6972,by decide⟩) (atomLeft ⟨6972,by decide⟩) (atomRight ⟨6972,by decide⟩) := by
  have hs : atomSpan ⟨6972,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6972,by decide⟩ = (⟨1101333981,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6972,by decide⟩ = (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6972_0_0j0
  · exact n6972_0_0j1
  · exact n6972_0_0j2
  · exact n6972_0_0j3
  · exact n6972_0_0j4
  · exact n6972_0_0j5
  · exact n6972_0_0j6
  · exact n6972_0_0j7
  · exact n6972_0_0j8
  · exact n6972_0_0j9
  · exact n6972_0_0j10
private theorem n6973_0_0j0 : SpanFeatureComponent (atomOwner ⟨6973,by decide⟩) 131 (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6973_0_0v (by simp) n6973_0_0t0
private theorem n6973_0_0j1 : SpanFeatureComponent (atomOwner ⟨6973,by decide⟩) 131 (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6973_0_0v (by simp) n6973_0_0t1
private theorem n6973_0_0j2 : SpanFeatureComponent (atomOwner ⟨6973,by decide⟩) 131 (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6973_0_0v (by simp) n6973_0_0t2
private theorem n6973_0_0j3 : SpanFeatureComponent (atomOwner ⟨6973,by decide⟩) 131 (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6973_0_0v (by simp) n6973_0_0t3
private theorem n6973_0_0j5 : SpanFeatureComponent (atomOwner ⟨6973,by decide⟩) 131 (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6973_0_0v (by simp) n6973_0_0t5
private theorem n6973_0_0j6 : SpanFeatureComponent (atomOwner ⟨6973,by decide⟩) 131 (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6973_0_0v (fun _ => activeSpan131) n6973_0_0t6
private theorem n6973_0_0j7 : SpanFeatureComponent (atomOwner ⟨6973,by decide⟩) 131 (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6973_0_0v (by simp) n6973_0_0t7
private theorem n6973_0_0j8 : SpanFeatureComponent (atomOwner ⟨6973,by decide⟩) 131 (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6973_0_0v (by simp) n6973_0_0t8
private theorem n6973_0_0j9 : SpanFeatureComponent (atomOwner ⟨6973,by decide⟩) 131 (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6973_0_0v (by simp) n6973_0_0t9
private theorem n6973_0_0j4 : SpanFeatureComponent (atomOwner ⟨6973,by decide⟩) 131 (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6973_valid endpointValue6974_valid endpointPass6973_4
private theorem n6973_0_0j10 : SpanFeatureComponent (atomOwner ⟨6973,by decide⟩) 131 (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6973_valid endpointValue6974_valid endpointPass6973_10
theorem atomReplay6973 : Numerics.SpanFeatureBounds (atomOwner ⟨6973,by decide⟩) (atomSpan ⟨6973,by decide⟩) (atomLeft ⟨6973,by decide⟩) (atomRight ⟨6973,by decide⟩) := by
  have hs : atomSpan ⟨6973,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6973,by decide⟩ = (⟨3717052903,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6973,by decide⟩ = (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6973_0_0j0
  · exact n6973_0_0j1
  · exact n6973_0_0j2
  · exact n6973_0_0j3
  · exact n6973_0_0j4
  · exact n6973_0_0j5
  · exact n6973_0_0j6
  · exact n6973_0_0j7
  · exact n6973_0_0j8
  · exact n6973_0_0j9
  · exact n6973_0_0j10
private theorem n6974_0_0j0 : SpanFeatureComponent (atomOwner ⟨6974,by decide⟩) 131 (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) (⟨17209049,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6974_0_0v (by simp) n6974_0_0t0
private theorem n6974_0_0j1 : SpanFeatureComponent (atomOwner ⟨6974,by decide⟩) 131 (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) (⟨17209049,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6974_0_0v (by simp) n6974_0_0t1
private theorem n6974_0_0j2 : SpanFeatureComponent (atomOwner ⟨6974,by decide⟩) 131 (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) (⟨17209049,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6974_0_0v (by simp) n6974_0_0t2
private theorem n6974_0_0j3 : SpanFeatureComponent (atomOwner ⟨6974,by decide⟩) 131 (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) (⟨17209049,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6974_0_0v (by simp) n6974_0_0t3
private theorem n6974_0_0j5 : SpanFeatureComponent (atomOwner ⟨6974,by decide⟩) 131 (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) (⟨17209049,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6974_0_0v (by simp) n6974_0_0t5
private theorem n6974_0_0j6 : SpanFeatureComponent (atomOwner ⟨6974,by decide⟩) 131 (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) (⟨17209049,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6974_0_0v (fun _ => activeSpan131) n6974_0_0t6
private theorem n6974_0_0j7 : SpanFeatureComponent (atomOwner ⟨6974,by decide⟩) 131 (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) (⟨17209049,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6974_0_0v (by simp) n6974_0_0t7
private theorem n6974_0_0j8 : SpanFeatureComponent (atomOwner ⟨6974,by decide⟩) 131 (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) (⟨17209049,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6974_0_0v (by simp) n6974_0_0t8
private theorem n6974_0_0j9 : SpanFeatureComponent (atomOwner ⟨6974,by decide⟩) 131 (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) (⟨17209049,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6974_0_0v (by simp) n6974_0_0t9
private theorem n6974_0_0j4 : SpanFeatureComponent (atomOwner ⟨6974,by decide⟩) 131 (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) (⟨17209049,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6974_valid endpointValue6975_valid endpointPass6974_4
private theorem n6974_0_0j10 : SpanFeatureComponent (atomOwner ⟨6974,by decide⟩) 131 (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) (⟨17209049,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6974_valid endpointValue6975_valid endpointPass6974_10
theorem atomReplay6974 : Numerics.SpanFeatureBounds (atomOwner ⟨6974,by decide⟩) (atomSpan ⟨6974,by decide⟩) (atomLeft ⟨6974,by decide⟩) (atomRight ⟨6974,by decide⟩) := by
  have hs : atomSpan ⟨6974,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6974,by decide⟩ = (⟨29736829621,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6974,by decide⟩ = (⟨17209049,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6974_0_0j0
  · exact n6974_0_0j1
  · exact n6974_0_0j2
  · exact n6974_0_0j3
  · exact n6974_0_0j4
  · exact n6974_0_0j5
  · exact n6974_0_0j6
  · exact n6974_0_0j7
  · exact n6974_0_0j8
  · exact n6974_0_0j9
  · exact n6974_0_0j10
private theorem n6975_0_0j0 : SpanFeatureComponent (atomOwner ⟨6975,by decide⟩) 131 (⟨17209049,26214400,by decide,by decide⟩ : ℚ) (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6975_0_0v (by simp) n6975_0_0t0
private theorem n6975_0_0j1 : SpanFeatureComponent (atomOwner ⟨6975,by decide⟩) 131 (⟨17209049,26214400,by decide,by decide⟩ : ℚ) (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6975_0_0v (by simp) n6975_0_0t1
private theorem n6975_0_0j2 : SpanFeatureComponent (atomOwner ⟨6975,by decide⟩) 131 (⟨17209049,26214400,by decide,by decide⟩ : ℚ) (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6975_0_0v (by simp) n6975_0_0t2
private theorem n6975_0_0j3 : SpanFeatureComponent (atomOwner ⟨6975,by decide⟩) 131 (⟨17209049,26214400,by decide,by decide⟩ : ℚ) (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6975_0_0v (by simp) n6975_0_0t3
private theorem n6975_0_0j5 : SpanFeatureComponent (atomOwner ⟨6975,by decide⟩) 131 (⟨17209049,26214400,by decide,by decide⟩ : ℚ) (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6975_0_0v (by simp) n6975_0_0t5
private theorem n6975_0_0j6 : SpanFeatureComponent (atomOwner ⟨6975,by decide⟩) 131 (⟨17209049,26214400,by decide,by decide⟩ : ℚ) (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6975_0_0v (fun _ => activeSpan131) n6975_0_0t6
private theorem n6975_0_0j7 : SpanFeatureComponent (atomOwner ⟨6975,by decide⟩) 131 (⟨17209049,26214400,by decide,by decide⟩ : ℚ) (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6975_0_0v (by simp) n6975_0_0t7
private theorem n6975_0_0j8 : SpanFeatureComponent (atomOwner ⟨6975,by decide⟩) 131 (⟨17209049,26214400,by decide,by decide⟩ : ℚ) (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6975_0_0v (by simp) n6975_0_0t8
private theorem n6975_0_0j9 : SpanFeatureComponent (atomOwner ⟨6975,by decide⟩) 131 (⟨17209049,26214400,by decide,by decide⟩ : ℚ) (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6975_0_0v (by simp) n6975_0_0t9
private theorem n6975_0_0j4 : SpanFeatureComponent (atomOwner ⟨6975,by decide⟩) 131 (⟨17209049,26214400,by decide,by decide⟩ : ℚ) (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6975_valid endpointValue6976_valid endpointPass6975_4
private theorem n6975_0_0j10 : SpanFeatureComponent (atomOwner ⟨6975,by decide⟩) 131 (⟨17209049,26214400,by decide,by decide⟩ : ℚ) (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6975_valid endpointValue6976_valid endpointPass6975_10
theorem atomReplay6975 : Numerics.SpanFeatureBounds (atomOwner ⟨6975,by decide⟩) (atomSpan ⟨6975,by decide⟩) (atomLeft ⟨6975,by decide⟩) (atomRight ⟨6975,by decide⟩) := by
  have hs : atomSpan ⟨6975,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6975,by decide⟩ = (⟨17209049,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6975,by decide⟩ = (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6975_0_0j0
  · exact n6975_0_0j1
  · exact n6975_0_0j2
  · exact n6975_0_0j3
  · exact n6975_0_0j4
  · exact n6975_0_0j5
  · exact n6975_0_0j6
  · exact n6975_0_0j7
  · exact n6975_0_0j8
  · exact n6975_0_0j9
  · exact n6975_0_0j10

theorem replayPart217 : CoversIndices AtomReplayed 6944 6976 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6944 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6944
  · intro h
    exact atomReplay6945
  · intro h
    exact atomReplay6946
  · intro h
    exact atomReplay6947
  · intro h
    exact atomReplay6948
  · intro h
    exact atomReplay6949
  · intro h
    exact atomReplay6950
  · intro h
    exact atomReplay6951
  · intro h
    exact atomReplay6952
  · intro h
    exact atomReplay6953
  · intro h
    exact atomReplay6954
  · intro h
    exact atomReplay6955
  · intro h
    exact atomReplay6956
  · intro h
    exact atomReplay6957
  · intro h
    exact atomReplay6958
  · intro h
    exact atomReplay6959
  · intro h
    exact atomReplay6960
  · intro h
    exact atomReplay6961
  · intro h
    exact atomReplay6962
  · intro h
    exact atomReplay6963
  · intro h
    exact atomReplay6964
  · intro h
    exact atomReplay6965
  · intro h
    exact atomReplay6966
  · intro h
    exact atomReplay6967
  · intro h
    exact atomReplay6968
  · intro h
    exact atomReplay6969
  · intro h
    exact atomReplay6970
  · intro h
    exact atomReplay6971
  · intro h
    exact atomReplay6972
  · intro h
    exact atomReplay6973
  · intro h
    exact atomReplay6974
  · intro h
    exact atomReplay6975
end Frankl.CertificateFeature
