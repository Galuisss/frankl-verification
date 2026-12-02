import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part223
import Frankl.CertificateFeatureReplay.Part221
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7136_0_0j0 : SpanFeatureComponent (atomOwner ⟨7136,by decide⟩) 131 (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) (⟨137997607,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7136_0_0v (by simp) n7136_0_0t0
private theorem n7136_0_0j1 : SpanFeatureComponent (atomOwner ⟨7136,by decide⟩) 131 (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) (⟨137997607,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7136_0_0v (by simp) n7136_0_0t1
private theorem n7136_0_0j2 : SpanFeatureComponent (atomOwner ⟨7136,by decide⟩) 131 (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) (⟨137997607,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7136_0_0v (by simp) n7136_0_0t2
private theorem n7136_0_0j3 : SpanFeatureComponent (atomOwner ⟨7136,by decide⟩) 131 (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) (⟨137997607,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7136_0_0v (by simp) n7136_0_0t3
private theorem n7136_0_0j5 : SpanFeatureComponent (atomOwner ⟨7136,by decide⟩) 131 (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) (⟨137997607,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7136_0_0v (by simp) n7136_0_0t5
private theorem n7136_0_0j6 : SpanFeatureComponent (atomOwner ⟨7136,by decide⟩) 131 (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) (⟨137997607,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7136_0_0v (fun _ => activeSpan131) n7136_0_0t6
private theorem n7136_0_0j7 : SpanFeatureComponent (atomOwner ⟨7136,by decide⟩) 131 (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) (⟨137997607,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7136_0_0v (by simp) n7136_0_0t7
private theorem n7136_0_0j8 : SpanFeatureComponent (atomOwner ⟨7136,by decide⟩) 131 (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) (⟨137997607,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7136_0_0v (by simp) n7136_0_0t8
private theorem n7136_0_0j9 : SpanFeatureComponent (atomOwner ⟨7136,by decide⟩) 131 (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) (⟨137997607,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7136_0_0v (by simp) n7136_0_0t9
private theorem n7136_0_0j4 : SpanFeatureComponent (atomOwner ⟨7136,by decide⟩) 131 (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) (⟨137997607,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7136_valid endpointValue7137_valid endpointPass7136_4
private theorem n7136_0_0j10 : SpanFeatureComponent (atomOwner ⟨7136,by decide⟩) 131 (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) (⟨137997607,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7136_valid endpointValue7137_valid endpointPass7136_10
theorem atomReplay7136 : Numerics.SpanFeatureBounds (atomOwner ⟨7136,by decide⟩) (atomSpan ⟨7136,by decide⟩) (atomLeft ⟨7136,by decide⟩) (atomRight ⟨7136,by decide⟩) := by
  have hs : atomSpan ⟨7136,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7136,by decide⟩ = (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7136,by decide⟩ = (⟨137997607,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7136_0_0j0
  · exact n7136_0_0j1
  · exact n7136_0_0j2
  · exact n7136_0_0j3
  · exact n7136_0_0j4
  · exact n7136_0_0j5
  · exact n7136_0_0j6
  · exact n7136_0_0j7
  · exact n7136_0_0j8
  · exact n7136_0_0j9
  · exact n7136_0_0j10
private theorem n7137_0_0j0 : SpanFeatureComponent (atomOwner ⟨7137,by decide⟩) 131 (⟨137997607,209715200,by decide,by decide⟩ : ℚ) (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7137_0_0v (by simp) n7137_0_0t0
private theorem n7137_0_0j1 : SpanFeatureComponent (atomOwner ⟨7137,by decide⟩) 131 (⟨137997607,209715200,by decide,by decide⟩ : ℚ) (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7137_0_0v (by simp) n7137_0_0t1
private theorem n7137_0_0j2 : SpanFeatureComponent (atomOwner ⟨7137,by decide⟩) 131 (⟨137997607,209715200,by decide,by decide⟩ : ℚ) (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7137_0_0v (by simp) n7137_0_0t2
private theorem n7137_0_0j3 : SpanFeatureComponent (atomOwner ⟨7137,by decide⟩) 131 (⟨137997607,209715200,by decide,by decide⟩ : ℚ) (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7137_0_0v (by simp) n7137_0_0t3
private theorem n7137_0_0j5 : SpanFeatureComponent (atomOwner ⟨7137,by decide⟩) 131 (⟨137997607,209715200,by decide,by decide⟩ : ℚ) (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7137_0_0v (by simp) n7137_0_0t5
private theorem n7137_0_0j6 : SpanFeatureComponent (atomOwner ⟨7137,by decide⟩) 131 (⟨137997607,209715200,by decide,by decide⟩ : ℚ) (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7137_0_0v (fun _ => activeSpan131) n7137_0_0t6
private theorem n7137_0_0j7 : SpanFeatureComponent (atomOwner ⟨7137,by decide⟩) 131 (⟨137997607,209715200,by decide,by decide⟩ : ℚ) (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7137_0_0v (by simp) n7137_0_0t7
private theorem n7137_0_0j8 : SpanFeatureComponent (atomOwner ⟨7137,by decide⟩) 131 (⟨137997607,209715200,by decide,by decide⟩ : ℚ) (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7137_0_0v (by simp) n7137_0_0t8
private theorem n7137_0_0j9 : SpanFeatureComponent (atomOwner ⟨7137,by decide⟩) 131 (⟨137997607,209715200,by decide,by decide⟩ : ℚ) (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7137_0_0v (by simp) n7137_0_0t9
private theorem n7137_0_0j4 : SpanFeatureComponent (atomOwner ⟨7137,by decide⟩) 131 (⟨137997607,209715200,by decide,by decide⟩ : ℚ) (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7137_valid endpointValue7138_valid endpointPass7137_4
private theorem n7137_0_0j10 : SpanFeatureComponent (atomOwner ⟨7137,by decide⟩) 131 (⟨137997607,209715200,by decide,by decide⟩ : ℚ) (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7137_valid endpointValue7138_valid endpointPass7137_10
theorem atomReplay7137 : Numerics.SpanFeatureBounds (atomOwner ⟨7137,by decide⟩) (atomSpan ⟨7137,by decide⟩) (atomLeft ⟨7137,by decide⟩) (atomRight ⟨7137,by decide⟩) := by
  have hs : atomSpan ⟨7137,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7137,by decide⟩ = (⟨137997607,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7137,by decide⟩ = (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7137_0_0j0
  · exact n7137_0_0j1
  · exact n7137_0_0j2
  · exact n7137_0_0j3
  · exact n7137_0_0j4
  · exact n7137_0_0j5
  · exact n7137_0_0j6
  · exact n7137_0_0j7
  · exact n7137_0_0j8
  · exact n7137_0_0j9
  · exact n7137_0_0j10
private theorem n7138_0_0j0 : SpanFeatureComponent (atomOwner ⟨7138,by decide⟩) 131 (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) (⟨58219433,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7138_0_0v (by simp) n7138_0_0t0
private theorem n7138_0_0j1 : SpanFeatureComponent (atomOwner ⟨7138,by decide⟩) 131 (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) (⟨58219433,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7138_0_0v (by simp) n7138_0_0t1
private theorem n7138_0_0j2 : SpanFeatureComponent (atomOwner ⟨7138,by decide⟩) 131 (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) (⟨58219433,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7138_0_0v (by simp) n7138_0_0t2
private theorem n7138_0_0j3 : SpanFeatureComponent (atomOwner ⟨7138,by decide⟩) 131 (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) (⟨58219433,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7138_0_0v (by simp) n7138_0_0t3
private theorem n7138_0_0j5 : SpanFeatureComponent (atomOwner ⟨7138,by decide⟩) 131 (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) (⟨58219433,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7138_0_0v (by simp) n7138_0_0t5
private theorem n7138_0_0j6 : SpanFeatureComponent (atomOwner ⟨7138,by decide⟩) 131 (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) (⟨58219433,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7138_0_0v (fun _ => activeSpan131) n7138_0_0t6
private theorem n7138_0_0j7 : SpanFeatureComponent (atomOwner ⟨7138,by decide⟩) 131 (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) (⟨58219433,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7138_0_0v (by simp) n7138_0_0t7
private theorem n7138_0_0j8 : SpanFeatureComponent (atomOwner ⟨7138,by decide⟩) 131 (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) (⟨58219433,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7138_0_0v (by simp) n7138_0_0t8
private theorem n7138_0_0j9 : SpanFeatureComponent (atomOwner ⟨7138,by decide⟩) 131 (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) (⟨58219433,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7138_0_0v (by simp) n7138_0_0t9
private theorem n7138_0_0j4 : SpanFeatureComponent (atomOwner ⟨7138,by decide⟩) 131 (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) (⟨58219433,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7138_valid endpointValue7139_valid endpointPass7138_4
private theorem n7138_0_0j10 : SpanFeatureComponent (atomOwner ⟨7138,by decide⟩) 131 (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) (⟨58219433,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7138_valid endpointValue7139_valid endpointPass7138_10
theorem atomReplay7138 : Numerics.SpanFeatureBounds (atomOwner ⟨7138,by decide⟩) (atomSpan ⟨7138,by decide⟩) (atomLeft ⟨7138,by decide⟩) (atomRight ⟨7138,by decide⟩) := by
  have hs : atomSpan ⟨7138,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7138,by decide⟩ = (⟨29807916569,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7138,by decide⟩ = (⟨58219433,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7138_0_0j0
  · exact n7138_0_0j1
  · exact n7138_0_0j2
  · exact n7138_0_0j3
  · exact n7138_0_0j4
  · exact n7138_0_0j5
  · exact n7138_0_0j6
  · exact n7138_0_0j7
  · exact n7138_0_0j8
  · exact n7138_0_0j9
  · exact n7138_0_0j10
private theorem n7139_0_0j0 : SpanFeatureComponent (atomOwner ⟨7139,by decide⟩) 131 (⟨58219433,88473600,by decide,by decide⟩ : ℚ) (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7139_0_0v (by simp) n7139_0_0t0
private theorem n7139_0_0j1 : SpanFeatureComponent (atomOwner ⟨7139,by decide⟩) 131 (⟨58219433,88473600,by decide,by decide⟩ : ℚ) (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7139_0_0v (by simp) n7139_0_0t1
private theorem n7139_0_0j2 : SpanFeatureComponent (atomOwner ⟨7139,by decide⟩) 131 (⟨58219433,88473600,by decide,by decide⟩ : ℚ) (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7139_0_0v (by simp) n7139_0_0t2
private theorem n7139_0_0j3 : SpanFeatureComponent (atomOwner ⟨7139,by decide⟩) 131 (⟨58219433,88473600,by decide,by decide⟩ : ℚ) (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7139_0_0v (by simp) n7139_0_0t3
private theorem n7139_0_0j5 : SpanFeatureComponent (atomOwner ⟨7139,by decide⟩) 131 (⟨58219433,88473600,by decide,by decide⟩ : ℚ) (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7139_0_0v (by simp) n7139_0_0t5
private theorem n7139_0_0j6 : SpanFeatureComponent (atomOwner ⟨7139,by decide⟩) 131 (⟨58219433,88473600,by decide,by decide⟩ : ℚ) (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7139_0_0v (fun _ => activeSpan131) n7139_0_0t6
private theorem n7139_0_0j7 : SpanFeatureComponent (atomOwner ⟨7139,by decide⟩) 131 (⟨58219433,88473600,by decide,by decide⟩ : ℚ) (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7139_0_0v (by simp) n7139_0_0t7
private theorem n7139_0_0j8 : SpanFeatureComponent (atomOwner ⟨7139,by decide⟩) 131 (⟨58219433,88473600,by decide,by decide⟩ : ℚ) (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7139_0_0v (by simp) n7139_0_0t8
private theorem n7139_0_0j9 : SpanFeatureComponent (atomOwner ⟨7139,by decide⟩) 131 (⟨58219433,88473600,by decide,by decide⟩ : ℚ) (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7139_0_0v (by simp) n7139_0_0t9
private theorem n7139_0_0j4 : SpanFeatureComponent (atomOwner ⟨7139,by decide⟩) 131 (⟨58219433,88473600,by decide,by decide⟩ : ℚ) (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7139_valid endpointValue7140_valid endpointPass7139_4
private theorem n7139_0_0j10 : SpanFeatureComponent (atomOwner ⟨7139,by decide⟩) 131 (⟨58219433,88473600,by decide,by decide⟩ : ℚ) (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7139_valid endpointValue7140_valid endpointPass7139_10
theorem atomReplay7139 : Numerics.SpanFeatureBounds (atomOwner ⟨7139,by decide⟩) (atomSpan ⟨7139,by decide⟩) (atomLeft ⟨7139,by decide⟩) (atomRight ⟨7139,by decide⟩) := by
  have hs : atomSpan ⟨7139,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7139,by decide⟩ = (⟨58219433,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7139,by decide⟩ = (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7139_0_0j0
  · exact n7139_0_0j1
  · exact n7139_0_0j2
  · exact n7139_0_0j3
  · exact n7139_0_0j4
  · exact n7139_0_0j5
  · exact n7139_0_0j6
  · exact n7139_0_0j7
  · exact n7139_0_0j8
  · exact n7139_0_0j9
  · exact n7139_0_0j10
private theorem n7140_0_0j0 : SpanFeatureComponent (atomOwner ⟨7140,by decide⟩) 131 (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7140_0_0v (by simp) n7140_0_0t0
private theorem n7140_0_0j1 : SpanFeatureComponent (atomOwner ⟨7140,by decide⟩) 131 (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7140_0_0v (by simp) n7140_0_0t1
private theorem n7140_0_0j2 : SpanFeatureComponent (atomOwner ⟨7140,by decide⟩) 131 (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7140_0_0v (by simp) n7140_0_0t2
private theorem n7140_0_0j3 : SpanFeatureComponent (atomOwner ⟨7140,by decide⟩) 131 (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7140_0_0v (by simp) n7140_0_0t3
private theorem n7140_0_0j5 : SpanFeatureComponent (atomOwner ⟨7140,by decide⟩) 131 (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7140_0_0v (by simp) n7140_0_0t5
private theorem n7140_0_0j6 : SpanFeatureComponent (atomOwner ⟨7140,by decide⟩) 131 (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7140_0_0v (fun _ => activeSpan131) n7140_0_0t6
private theorem n7140_0_0j7 : SpanFeatureComponent (atomOwner ⟨7140,by decide⟩) 131 (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7140_0_0v (by simp) n7140_0_0t7
private theorem n7140_0_0j8 : SpanFeatureComponent (atomOwner ⟨7140,by decide⟩) 131 (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7140_0_0v (by simp) n7140_0_0t8
private theorem n7140_0_0j9 : SpanFeatureComponent (atomOwner ⟨7140,by decide⟩) 131 (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7140_0_0v (by simp) n7140_0_0t9
private theorem n7140_0_0j4 : SpanFeatureComponent (atomOwner ⟨7140,by decide⟩) 131 (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7140_valid endpointValue7141_valid endpointPass7140_4
private theorem n7140_0_0j10 : SpanFeatureComponent (atomOwner ⟨7140,by decide⟩) 131 (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7140_valid endpointValue7141_valid endpointPass7140_10
theorem atomReplay7140 : Numerics.SpanFeatureBounds (atomOwner ⟨7140,by decide⟩) (atomSpan ⟨7140,by decide⟩) (atomLeft ⟨7140,by decide⟩) (atomRight ⟨7140,by decide⟩) := by
  have hs : atomSpan ⟨7140,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7140,by decide⟩ = (⟨1104028981,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7140,by decide⟩ = (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7140_0_0j0
  · exact n7140_0_0j1
  · exact n7140_0_0j2
  · exact n7140_0_0j3
  · exact n7140_0_0j4
  · exact n7140_0_0j5
  · exact n7140_0_0j6
  · exact n7140_0_0j7
  · exact n7140_0_0j8
  · exact n7140_0_0j9
  · exact n7140_0_0j10
private theorem n7141_0_0j0 : SpanFeatureComponent (atomOwner ⟨7141,by decide⟩) 131 (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7141_0_0v (by simp) n7141_0_0t0
private theorem n7141_0_0j1 : SpanFeatureComponent (atomOwner ⟨7141,by decide⟩) 131 (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7141_0_0v (by simp) n7141_0_0t1
private theorem n7141_0_0j2 : SpanFeatureComponent (atomOwner ⟨7141,by decide⟩) 131 (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7141_0_0v (by simp) n7141_0_0t2
private theorem n7141_0_0j3 : SpanFeatureComponent (atomOwner ⟨7141,by decide⟩) 131 (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7141_0_0v (by simp) n7141_0_0t3
private theorem n7141_0_0j5 : SpanFeatureComponent (atomOwner ⟨7141,by decide⟩) 131 (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7141_0_0v (by simp) n7141_0_0t5
private theorem n7141_0_0j6 : SpanFeatureComponent (atomOwner ⟨7141,by decide⟩) 131 (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7141_0_0v (fun _ => activeSpan131) n7141_0_0t6
private theorem n7141_0_0j7 : SpanFeatureComponent (atomOwner ⟨7141,by decide⟩) 131 (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7141_0_0v (by simp) n7141_0_0t7
private theorem n7141_0_0j8 : SpanFeatureComponent (atomOwner ⟨7141,by decide⟩) 131 (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7141_0_0v (by simp) n7141_0_0t8
private theorem n7141_0_0j9 : SpanFeatureComponent (atomOwner ⟨7141,by decide⟩) 131 (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7141_0_0v (by simp) n7141_0_0t9
private theorem n7141_0_0j4 : SpanFeatureComponent (atomOwner ⟨7141,by decide⟩) 131 (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7141_valid endpointValue7142_valid endpointPass7141_4
private theorem n7141_0_0j10 : SpanFeatureComponent (atomOwner ⟨7141,by decide⟩) 131 (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7141_valid endpointValue7142_valid endpointPass7141_10
theorem atomReplay7141 : Numerics.SpanFeatureBounds (atomOwner ⟨7141,by decide⟩) (atomSpan ⟨7141,by decide⟩) (atomLeft ⟨7141,by decide⟩) (atomRight ⟨7141,by decide⟩) := by
  have hs : atomSpan ⟨7141,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7141,by decide⟩ = (⟨3726151867,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7141,by decide⟩ = (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7141_0_0j0
  · exact n7141_0_0j1
  · exact n7141_0_0j2
  · exact n7141_0_0j3
  · exact n7141_0_0j4
  · exact n7141_0_0j5
  · exact n7141_0_0j6
  · exact n7141_0_0j7
  · exact n7141_0_0j8
  · exact n7141_0_0j9
  · exact n7141_0_0j10
private theorem n7142_0_0j0 : SpanFeatureComponent (atomOwner ⟨7142,by decide⟩) 131 (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) (⟨17251203,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7142_0_0v (by simp) n7142_0_0t0
private theorem n7142_0_0j1 : SpanFeatureComponent (atomOwner ⟨7142,by decide⟩) 131 (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) (⟨17251203,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7142_0_0v (by simp) n7142_0_0t1
private theorem n7142_0_0j2 : SpanFeatureComponent (atomOwner ⟨7142,by decide⟩) 131 (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) (⟨17251203,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7142_0_0v (by simp) n7142_0_0t2
private theorem n7142_0_0j3 : SpanFeatureComponent (atomOwner ⟨7142,by decide⟩) 131 (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) (⟨17251203,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7142_0_0v (by simp) n7142_0_0t3
private theorem n7142_0_0j5 : SpanFeatureComponent (atomOwner ⟨7142,by decide⟩) 131 (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) (⟨17251203,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7142_0_0v (by simp) n7142_0_0t5
private theorem n7142_0_0j6 : SpanFeatureComponent (atomOwner ⟨7142,by decide⟩) 131 (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) (⟨17251203,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7142_0_0v (fun _ => activeSpan131) n7142_0_0t6
private theorem n7142_0_0j7 : SpanFeatureComponent (atomOwner ⟨7142,by decide⟩) 131 (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) (⟨17251203,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7142_0_0v (by simp) n7142_0_0t7
private theorem n7142_0_0j8 : SpanFeatureComponent (atomOwner ⟨7142,by decide⟩) 131 (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) (⟨17251203,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7142_0_0v (by simp) n7142_0_0t8
private theorem n7142_0_0j9 : SpanFeatureComponent (atomOwner ⟨7142,by decide⟩) 131 (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) (⟨17251203,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7142_0_0v (by simp) n7142_0_0t9
private theorem n7142_0_0j4 : SpanFeatureComponent (atomOwner ⟨7142,by decide⟩) 131 (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) (⟨17251203,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7142_valid endpointValue7143_valid endpointPass7142_4
private theorem n7142_0_0j10 : SpanFeatureComponent (atomOwner ⟨7142,by decide⟩) 131 (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) (⟨17251203,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7142_valid endpointValue7143_valid endpointPass7142_10
theorem atomReplay7142 : Numerics.SpanFeatureBounds (atomOwner ⟨7142,by decide⟩) (atomSpan ⟨7142,by decide⟩) (atomLeft ⟨7142,by decide⟩) (atomRight ⟨7142,by decide⟩) := by
  have hs : atomSpan ⟨7142,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7142,by decide⟩ = (⟨29809647037,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7142,by decide⟩ = (⟨17251203,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7142_0_0j0
  · exact n7142_0_0j1
  · exact n7142_0_0j2
  · exact n7142_0_0j3
  · exact n7142_0_0j4
  · exact n7142_0_0j5
  · exact n7142_0_0j6
  · exact n7142_0_0j7
  · exact n7142_0_0j8
  · exact n7142_0_0j9
  · exact n7142_0_0j10
private theorem n7143_0_0j0 : SpanFeatureComponent (atomOwner ⟨7143,by decide⟩) 131 (⟨17251203,26214400,by decide,by decide⟩ : ℚ) (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7143_0_0v (by simp) n7143_0_0t0
private theorem n7143_0_0j1 : SpanFeatureComponent (atomOwner ⟨7143,by decide⟩) 131 (⟨17251203,26214400,by decide,by decide⟩ : ℚ) (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7143_0_0v (by simp) n7143_0_0t1
private theorem n7143_0_0j2 : SpanFeatureComponent (atomOwner ⟨7143,by decide⟩) 131 (⟨17251203,26214400,by decide,by decide⟩ : ℚ) (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7143_0_0v (by simp) n7143_0_0t2
private theorem n7143_0_0j3 : SpanFeatureComponent (atomOwner ⟨7143,by decide⟩) 131 (⟨17251203,26214400,by decide,by decide⟩ : ℚ) (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7143_0_0v (by simp) n7143_0_0t3
private theorem n7143_0_0j5 : SpanFeatureComponent (atomOwner ⟨7143,by decide⟩) 131 (⟨17251203,26214400,by decide,by decide⟩ : ℚ) (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7143_0_0v (by simp) n7143_0_0t5
private theorem n7143_0_0j6 : SpanFeatureComponent (atomOwner ⟨7143,by decide⟩) 131 (⟨17251203,26214400,by decide,by decide⟩ : ℚ) (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7143_0_0v (fun _ => activeSpan131) n7143_0_0t6
private theorem n7143_0_0j7 : SpanFeatureComponent (atomOwner ⟨7143,by decide⟩) 131 (⟨17251203,26214400,by decide,by decide⟩ : ℚ) (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7143_0_0v (by simp) n7143_0_0t7
private theorem n7143_0_0j8 : SpanFeatureComponent (atomOwner ⟨7143,by decide⟩) 131 (⟨17251203,26214400,by decide,by decide⟩ : ℚ) (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7143_0_0v (by simp) n7143_0_0t8
private theorem n7143_0_0j9 : SpanFeatureComponent (atomOwner ⟨7143,by decide⟩) 131 (⟨17251203,26214400,by decide,by decide⟩ : ℚ) (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7143_0_0v (by simp) n7143_0_0t9
private theorem n7143_0_0j4 : SpanFeatureComponent (atomOwner ⟨7143,by decide⟩) 131 (⟨17251203,26214400,by decide,by decide⟩ : ℚ) (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7143_valid endpointValue7144_valid endpointPass7143_4
private theorem n7143_0_0j10 : SpanFeatureComponent (atomOwner ⟨7143,by decide⟩) 131 (⟨17251203,26214400,by decide,by decide⟩ : ℚ) (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7143_valid endpointValue7144_valid endpointPass7143_10
theorem atomReplay7143 : Numerics.SpanFeatureBounds (atomOwner ⟨7143,by decide⟩) (atomSpan ⟨7143,by decide⟩) (atomLeft ⟨7143,by decide⟩) (atomRight ⟨7143,by decide⟩) := by
  have hs : atomSpan ⟨7143,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7143,by decide⟩ = (⟨17251203,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7143,by decide⟩ = (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7143_0_0j0
  · exact n7143_0_0j1
  · exact n7143_0_0j2
  · exact n7143_0_0j3
  · exact n7143_0_0j4
  · exact n7143_0_0j5
  · exact n7143_0_0j6
  · exact n7143_0_0j7
  · exact n7143_0_0j8
  · exact n7143_0_0j9
  · exact n7143_0_0j10
private theorem n7144_0_0j0 : SpanFeatureComponent (atomOwner ⟨7144,by decide⟩) 131 (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7144_0_0v (by simp) n7144_0_0t0
private theorem n7144_0_0j1 : SpanFeatureComponent (atomOwner ⟨7144,by decide⟩) 131 (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7144_0_0v (by simp) n7144_0_0t1
private theorem n7144_0_0j2 : SpanFeatureComponent (atomOwner ⟨7144,by decide⟩) 131 (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7144_0_0v (by simp) n7144_0_0t2
private theorem n7144_0_0j3 : SpanFeatureComponent (atomOwner ⟨7144,by decide⟩) 131 (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7144_0_0v (by simp) n7144_0_0t3
private theorem n7144_0_0j5 : SpanFeatureComponent (atomOwner ⟨7144,by decide⟩) 131 (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7144_0_0v (by simp) n7144_0_0t5
private theorem n7144_0_0j6 : SpanFeatureComponent (atomOwner ⟨7144,by decide⟩) 131 (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7144_0_0v (fun _ => activeSpan131) n7144_0_0t6
private theorem n7144_0_0j7 : SpanFeatureComponent (atomOwner ⟨7144,by decide⟩) 131 (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7144_0_0v (by simp) n7144_0_0t7
private theorem n7144_0_0j8 : SpanFeatureComponent (atomOwner ⟨7144,by decide⟩) 131 (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7144_0_0v (by simp) n7144_0_0t8
private theorem n7144_0_0j9 : SpanFeatureComponent (atomOwner ⟨7144,by decide⟩) 131 (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7144_0_0v (by simp) n7144_0_0t9
private theorem n7144_0_0j4 : SpanFeatureComponent (atomOwner ⟨7144,by decide⟩) 131 (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7144_valid endpointValue7145_valid endpointPass7144_4
private theorem n7144_0_0j10 : SpanFeatureComponent (atomOwner ⟨7144,by decide⟩) 131 (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7144_valid endpointValue7145_valid endpointPass7144_10
theorem atomReplay7144 : Numerics.SpanFeatureBounds (atomOwner ⟨7144,by decide⟩) (atomSpan ⟨7144,by decide⟩) (atomLeft ⟨7144,by decide⟩) (atomRight ⟨7144,by decide⟩) := by
  have hs : atomSpan ⟨7144,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7144,by decide⟩ = (⟨29810510171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7144,by decide⟩ = (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7144_0_0j0
  · exact n7144_0_0j1
  · exact n7144_0_0j2
  · exact n7144_0_0j3
  · exact n7144_0_0j4
  · exact n7144_0_0j5
  · exact n7144_0_0j6
  · exact n7144_0_0j7
  · exact n7144_0_0j8
  · exact n7144_0_0j9
  · exact n7144_0_0j10
private theorem n7145_0_0j0 : SpanFeatureComponent (atomOwner ⟨7145,by decide⟩) 131 (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7145_0_0v (by simp) n7145_0_0t0
private theorem n7145_0_0j1 : SpanFeatureComponent (atomOwner ⟨7145,by decide⟩) 131 (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7145_0_0v (by simp) n7145_0_0t1
private theorem n7145_0_0j2 : SpanFeatureComponent (atomOwner ⟨7145,by decide⟩) 131 (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7145_0_0v (by simp) n7145_0_0t2
private theorem n7145_0_0j3 : SpanFeatureComponent (atomOwner ⟨7145,by decide⟩) 131 (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7145_0_0v (by simp) n7145_0_0t3
private theorem n7145_0_0j5 : SpanFeatureComponent (atomOwner ⟨7145,by decide⟩) 131 (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7145_0_0v (by simp) n7145_0_0t5
private theorem n7145_0_0j6 : SpanFeatureComponent (atomOwner ⟨7145,by decide⟩) 131 (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7145_0_0v (fun _ => activeSpan131) n7145_0_0t6
private theorem n7145_0_0j7 : SpanFeatureComponent (atomOwner ⟨7145,by decide⟩) 131 (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7145_0_0v (by simp) n7145_0_0t7
private theorem n7145_0_0j8 : SpanFeatureComponent (atomOwner ⟨7145,by decide⟩) 131 (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7145_0_0v (by simp) n7145_0_0t8
private theorem n7145_0_0j9 : SpanFeatureComponent (atomOwner ⟨7145,by decide⟩) 131 (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7145_0_0v (by simp) n7145_0_0t9
private theorem n7145_0_0j4 : SpanFeatureComponent (atomOwner ⟨7145,by decide⟩) 131 (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7145_valid endpointValue7146_valid endpointPass7145_4
private theorem n7145_0_0j10 : SpanFeatureComponent (atomOwner ⟨7145,by decide⟩) 131 (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7145_valid endpointValue7146_valid endpointPass7145_10
theorem atomReplay7145 : Numerics.SpanFeatureBounds (atomOwner ⟨7145,by decide⟩) (atomSpan ⟨7145,by decide⟩) (atomLeft ⟨7145,by decide⟩) (atomRight ⟨7145,by decide⟩) := by
  have hs : atomSpan ⟨7145,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7145,by decide⟩ = (⟨3726367649,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7145,by decide⟩ = (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7145_0_0j0
  · exact n7145_0_0j1
  · exact n7145_0_0j2
  · exact n7145_0_0j3
  · exact n7145_0_0j4
  · exact n7145_0_0j5
  · exact n7145_0_0j6
  · exact n7145_0_0j7
  · exact n7145_0_0j8
  · exact n7145_0_0j9
  · exact n7145_0_0j10
private theorem n7146_0_0j0 : SpanFeatureComponent (atomOwner ⟨7146,by decide⟩) 131 (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) (⟨113723,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7146_0_0v (by simp) n7146_0_0t0
private theorem n7146_0_0j1 : SpanFeatureComponent (atomOwner ⟨7146,by decide⟩) 131 (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) (⟨113723,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7146_0_0v (by simp) n7146_0_0t1
private theorem n7146_0_0j2 : SpanFeatureComponent (atomOwner ⟨7146,by decide⟩) 131 (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) (⟨113723,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7146_0_0v (by simp) n7146_0_0t2
private theorem n7146_0_0j3 : SpanFeatureComponent (atomOwner ⟨7146,by decide⟩) 131 (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) (⟨113723,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7146_0_0v (by simp) n7146_0_0t3
private theorem n7146_0_0j5 : SpanFeatureComponent (atomOwner ⟨7146,by decide⟩) 131 (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) (⟨113723,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7146_0_0v (by simp) n7146_0_0t5
private theorem n7146_0_0j6 : SpanFeatureComponent (atomOwner ⟨7146,by decide⟩) 131 (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) (⟨113723,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7146_0_0v (fun _ => activeSpan131) n7146_0_0t6
private theorem n7146_0_0j7 : SpanFeatureComponent (atomOwner ⟨7146,by decide⟩) 131 (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) (⟨113723,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7146_0_0v (by simp) n7146_0_0t7
private theorem n7146_0_0j8 : SpanFeatureComponent (atomOwner ⟨7146,by decide⟩) 131 (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) (⟨113723,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7146_0_0v (by simp) n7146_0_0t8
private theorem n7146_0_0j9 : SpanFeatureComponent (atomOwner ⟨7146,by decide⟩) 131 (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) (⟨113723,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7146_0_0v (by simp) n7146_0_0t9
private theorem n7146_0_0j4 : SpanFeatureComponent (atomOwner ⟨7146,by decide⟩) 131 (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) (⟨113723,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7146_valid endpointValue7147_valid endpointPass7146_4
private theorem n7146_0_0j10 : SpanFeatureComponent (atomOwner ⟨7146,by decide⟩) 131 (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) (⟨113723,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7146_valid endpointValue7147_valid endpointPass7146_10
theorem atomReplay7146 : Numerics.SpanFeatureBounds (atomOwner ⟨7146,by decide⟩) (atomSpan ⟨7146,by decide⟩) (atomLeft ⟨7146,by decide⟩) (atomRight ⟨7146,by decide⟩) := by
  have hs : atomSpan ⟨7146,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7146,by decide⟩ = (⟨1104124883,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7146,by decide⟩ = (⟨113723,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7146_0_0j0
  · exact n7146_0_0j1
  · exact n7146_0_0j2
  · exact n7146_0_0j3
  · exact n7146_0_0j4
  · exact n7146_0_0j5
  · exact n7146_0_0j6
  · exact n7146_0_0j7
  · exact n7146_0_0j8
  · exact n7146_0_0j9
  · exact n7146_0_0j10
private theorem n7147_0_0j0 : SpanFeatureComponent (atomOwner ⟨7147,by decide⟩) 131 (⟨113723,172800,by decide,by decide⟩ : ℚ) (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7147_0_0v (by simp) n7147_0_0t0
private theorem n7147_0_0j1 : SpanFeatureComponent (atomOwner ⟨7147,by decide⟩) 131 (⟨113723,172800,by decide,by decide⟩ : ℚ) (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7147_0_0v (by simp) n7147_0_0t1
private theorem n7147_0_0j2 : SpanFeatureComponent (atomOwner ⟨7147,by decide⟩) 131 (⟨113723,172800,by decide,by decide⟩ : ℚ) (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7147_0_0v (by simp) n7147_0_0t2
private theorem n7147_0_0j3 : SpanFeatureComponent (atomOwner ⟨7147,by decide⟩) 131 (⟨113723,172800,by decide,by decide⟩ : ℚ) (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7147_0_0v (by simp) n7147_0_0t3
private theorem n7147_0_0j5 : SpanFeatureComponent (atomOwner ⟨7147,by decide⟩) 131 (⟨113723,172800,by decide,by decide⟩ : ℚ) (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7147_0_0v (by simp) n7147_0_0t5
private theorem n7147_0_0j6 : SpanFeatureComponent (atomOwner ⟨7147,by decide⟩) 131 (⟨113723,172800,by decide,by decide⟩ : ℚ) (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7147_0_0v (fun _ => activeSpan131) n7147_0_0t6
private theorem n7147_0_0j7 : SpanFeatureComponent (atomOwner ⟨7147,by decide⟩) 131 (⟨113723,172800,by decide,by decide⟩ : ℚ) (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7147_0_0v (by simp) n7147_0_0t7
private theorem n7147_0_0j8 : SpanFeatureComponent (atomOwner ⟨7147,by decide⟩) 131 (⟨113723,172800,by decide,by decide⟩ : ℚ) (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7147_0_0v (by simp) n7147_0_0t8
private theorem n7147_0_0j9 : SpanFeatureComponent (atomOwner ⟨7147,by decide⟩) 131 (⟨113723,172800,by decide,by decide⟩ : ℚ) (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7147_0_0v (by simp) n7147_0_0t9
private theorem n7147_0_0j4 : SpanFeatureComponent (atomOwner ⟨7147,by decide⟩) 131 (⟨113723,172800,by decide,by decide⟩ : ℚ) (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7147_valid endpointValue7148_valid endpointPass7147_4
private theorem n7147_0_0j10 : SpanFeatureComponent (atomOwner ⟨7147,by decide⟩) 131 (⟨113723,172800,by decide,by decide⟩ : ℚ) (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7147_valid endpointValue7148_valid endpointPass7147_10
theorem atomReplay7147 : Numerics.SpanFeatureBounds (atomOwner ⟨7147,by decide⟩) (atomSpan ⟨7147,by decide⟩) (atomLeft ⟨7147,by decide⟩) (atomRight ⟨7147,by decide⟩) := by
  have hs : atomSpan ⟨7147,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7147,by decide⟩ = (⟨113723,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7147,by decide⟩ = (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7147_0_0j0
  · exact n7147_0_0j1
  · exact n7147_0_0j2
  · exact n7147_0_0j3
  · exact n7147_0_0j4
  · exact n7147_0_0j5
  · exact n7147_0_0j6
  · exact n7147_0_0j7
  · exact n7147_0_0j8
  · exact n7147_0_0j9
  · exact n7147_0_0j10
private theorem n7148_0_0j0 : SpanFeatureComponent (atomOwner ⟨7148,by decide⟩) 131 (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) (⟨138021581,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7148_0_0v (by simp) n7148_0_0t0
private theorem n7148_0_0j1 : SpanFeatureComponent (atomOwner ⟨7148,by decide⟩) 131 (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) (⟨138021581,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7148_0_0v (by simp) n7148_0_0t1
private theorem n7148_0_0j2 : SpanFeatureComponent (atomOwner ⟨7148,by decide⟩) 131 (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) (⟨138021581,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7148_0_0v (by simp) n7148_0_0t2
private theorem n7148_0_0j3 : SpanFeatureComponent (atomOwner ⟨7148,by decide⟩) 131 (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) (⟨138021581,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7148_0_0v (by simp) n7148_0_0t3
private theorem n7148_0_0j5 : SpanFeatureComponent (atomOwner ⟨7148,by decide⟩) 131 (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) (⟨138021581,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7148_0_0v (by simp) n7148_0_0t5
private theorem n7148_0_0j6 : SpanFeatureComponent (atomOwner ⟨7148,by decide⟩) 131 (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) (⟨138021581,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7148_0_0v (fun _ => activeSpan131) n7148_0_0t6
private theorem n7148_0_0j7 : SpanFeatureComponent (atomOwner ⟨7148,by decide⟩) 131 (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) (⟨138021581,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7148_0_0v (by simp) n7148_0_0t7
private theorem n7148_0_0j8 : SpanFeatureComponent (atomOwner ⟨7148,by decide⟩) 131 (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) (⟨138021581,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7148_0_0v (by simp) n7148_0_0t8
private theorem n7148_0_0j9 : SpanFeatureComponent (atomOwner ⟨7148,by decide⟩) 131 (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) (⟨138021581,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7148_0_0v (by simp) n7148_0_0t9
private theorem n7148_0_0j4 : SpanFeatureComponent (atomOwner ⟨7148,by decide⟩) 131 (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) (⟨138021581,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7148_valid endpointValue7149_valid endpointPass7148_4
private theorem n7148_0_0j10 : SpanFeatureComponent (atomOwner ⟨7148,by decide⟩) 131 (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) (⟨138021581,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7148_valid endpointValue7149_valid endpointPass7148_10
theorem atomReplay7148 : Numerics.SpanFeatureBounds (atomOwner ⟨7148,by decide⟩) (atomSpan ⟨7148,by decide⟩) (atomLeft ⟨7148,by decide⟩) (atomRight ⟨7148,by decide⟩) := by
  have hs : atomSpan ⟨7148,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7148,by decide⟩ = (⟨29812231999,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7148,by decide⟩ = (⟨138021581,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7148_0_0j0
  · exact n7148_0_0j1
  · exact n7148_0_0j2
  · exact n7148_0_0j3
  · exact n7148_0_0j4
  · exact n7148_0_0j5
  · exact n7148_0_0j6
  · exact n7148_0_0j7
  · exact n7148_0_0j8
  · exact n7148_0_0j9
  · exact n7148_0_0j10
private theorem n7149_0_0j0 : SpanFeatureComponent (atomOwner ⟨7149,by decide⟩) 131 (⟨138021581,209715200,by decide,by decide⟩ : ℚ) (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7149_0_0v (by simp) n7149_0_0t0
private theorem n7149_0_0j1 : SpanFeatureComponent (atomOwner ⟨7149,by decide⟩) 131 (⟨138021581,209715200,by decide,by decide⟩ : ℚ) (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7149_0_0v (by simp) n7149_0_0t1
private theorem n7149_0_0j2 : SpanFeatureComponent (atomOwner ⟨7149,by decide⟩) 131 (⟨138021581,209715200,by decide,by decide⟩ : ℚ) (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7149_0_0v (by simp) n7149_0_0t2
private theorem n7149_0_0j3 : SpanFeatureComponent (atomOwner ⟨7149,by decide⟩) 131 (⟨138021581,209715200,by decide,by decide⟩ : ℚ) (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7149_0_0v (by simp) n7149_0_0t3
private theorem n7149_0_0j5 : SpanFeatureComponent (atomOwner ⟨7149,by decide⟩) 131 (⟨138021581,209715200,by decide,by decide⟩ : ℚ) (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7149_0_0v (by simp) n7149_0_0t5
private theorem n7149_0_0j6 : SpanFeatureComponent (atomOwner ⟨7149,by decide⟩) 131 (⟨138021581,209715200,by decide,by decide⟩ : ℚ) (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7149_0_0v (fun _ => activeSpan131) n7149_0_0t6
private theorem n7149_0_0j7 : SpanFeatureComponent (atomOwner ⟨7149,by decide⟩) 131 (⟨138021581,209715200,by decide,by decide⟩ : ℚ) (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7149_0_0v (by simp) n7149_0_0t7
private theorem n7149_0_0j8 : SpanFeatureComponent (atomOwner ⟨7149,by decide⟩) 131 (⟨138021581,209715200,by decide,by decide⟩ : ℚ) (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7149_0_0v (by simp) n7149_0_0t8
private theorem n7149_0_0j9 : SpanFeatureComponent (atomOwner ⟨7149,by decide⟩) 131 (⟨138021581,209715200,by decide,by decide⟩ : ℚ) (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7149_0_0v (by simp) n7149_0_0t9
private theorem n7149_0_0j4 : SpanFeatureComponent (atomOwner ⟨7149,by decide⟩) 131 (⟨138021581,209715200,by decide,by decide⟩ : ℚ) (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7149_valid endpointValue7150_valid endpointPass7149_4
private theorem n7149_0_0j10 : SpanFeatureComponent (atomOwner ⟨7149,by decide⟩) 131 (⟨138021581,209715200,by decide,by decide⟩ : ℚ) (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7149_valid endpointValue7150_valid endpointPass7149_10
theorem atomReplay7149 : Numerics.SpanFeatureBounds (atomOwner ⟨7149,by decide⟩) (atomSpan ⟨7149,by decide⟩) (atomLeft ⟨7149,by decide⟩) (atomRight ⟨7149,by decide⟩) := by
  have hs : atomSpan ⟨7149,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7149,by decide⟩ = (⟨138021581,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7149,by decide⟩ = (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7149_0_0j0
  · exact n7149_0_0j1
  · exact n7149_0_0j2
  · exact n7149_0_0j3
  · exact n7149_0_0j4
  · exact n7149_0_0j5
  · exact n7149_0_0j6
  · exact n7149_0_0j7
  · exact n7149_0_0j8
  · exact n7149_0_0j9
  · exact n7149_0_0j10
private theorem n7150_0_0j0 : SpanFeatureComponent (atomOwner ⟨7150,by decide⟩) 131 (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) (⟨465836239,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7150_0_0v (by simp) n7150_0_0t0
private theorem n7150_0_0j1 : SpanFeatureComponent (atomOwner ⟨7150,by decide⟩) 131 (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) (⟨465836239,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7150_0_0v (by simp) n7150_0_0t1
private theorem n7150_0_0j2 : SpanFeatureComponent (atomOwner ⟨7150,by decide⟩) 131 (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) (⟨465836239,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7150_0_0v (by simp) n7150_0_0t2
private theorem n7150_0_0j3 : SpanFeatureComponent (atomOwner ⟨7150,by decide⟩) 131 (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) (⟨465836239,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7150_0_0v (by simp) n7150_0_0t3
private theorem n7150_0_0j5 : SpanFeatureComponent (atomOwner ⟨7150,by decide⟩) 131 (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) (⟨465836239,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7150_0_0v (by simp) n7150_0_0t5
private theorem n7150_0_0j6 : SpanFeatureComponent (atomOwner ⟨7150,by decide⟩) 131 (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) (⟨465836239,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7150_0_0v (fun _ => activeSpan131) n7150_0_0t6
private theorem n7150_0_0j7 : SpanFeatureComponent (atomOwner ⟨7150,by decide⟩) 131 (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) (⟨465836239,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7150_0_0v (by simp) n7150_0_0t7
private theorem n7150_0_0j8 : SpanFeatureComponent (atomOwner ⟨7150,by decide⟩) 131 (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) (⟨465836239,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7150_0_0v (by simp) n7150_0_0t8
private theorem n7150_0_0j9 : SpanFeatureComponent (atomOwner ⟨7150,by decide⟩) 131 (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) (⟨465836239,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7150_0_0v (by simp) n7150_0_0t9
private theorem n7150_0_0j4 : SpanFeatureComponent (atomOwner ⟨7150,by decide⟩) 131 (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) (⟨465836239,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7150_valid endpointValue7151_valid endpointPass7150_4
private theorem n7150_0_0j10 : SpanFeatureComponent (atomOwner ⟨7150,by decide⟩) 131 (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) (⟨465836239,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7150_valid endpointValue7151_valid endpointPass7150_10
theorem atomReplay7150 : Numerics.SpanFeatureBounds (atomOwner ⟨7150,by decide⟩) (atomSpan ⟨7150,by decide⟩) (atomLeft ⟨7150,by decide⟩) (atomRight ⟨7150,by decide⟩) := by
  have hs : atomSpan ⟨7150,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7150,by decide⟩ = (⟨29813090597,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7150,by decide⟩ = (⟨465836239,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7150_0_0j0
  · exact n7150_0_0j1
  · exact n7150_0_0j2
  · exact n7150_0_0j3
  · exact n7150_0_0j4
  · exact n7150_0_0j5
  · exact n7150_0_0j6
  · exact n7150_0_0j7
  · exact n7150_0_0j8
  · exact n7150_0_0j9
  · exact n7150_0_0j10
private theorem n7151_0_0j0 : SpanFeatureComponent (atomOwner ⟨7151,by decide⟩) 131 (⟨465836239,707788800,by decide,by decide⟩ : ℚ) (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7151_0_0v (by simp) n7151_0_0t0
private theorem n7151_0_0j1 : SpanFeatureComponent (atomOwner ⟨7151,by decide⟩) 131 (⟨465836239,707788800,by decide,by decide⟩ : ℚ) (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7151_0_0v (by simp) n7151_0_0t1
private theorem n7151_0_0j2 : SpanFeatureComponent (atomOwner ⟨7151,by decide⟩) 131 (⟨465836239,707788800,by decide,by decide⟩ : ℚ) (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7151_0_0v (by simp) n7151_0_0t2
private theorem n7151_0_0j3 : SpanFeatureComponent (atomOwner ⟨7151,by decide⟩) 131 (⟨465836239,707788800,by decide,by decide⟩ : ℚ) (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7151_0_0v (by simp) n7151_0_0t3
private theorem n7151_0_0j5 : SpanFeatureComponent (atomOwner ⟨7151,by decide⟩) 131 (⟨465836239,707788800,by decide,by decide⟩ : ℚ) (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7151_0_0v (by simp) n7151_0_0t5
private theorem n7151_0_0j6 : SpanFeatureComponent (atomOwner ⟨7151,by decide⟩) 131 (⟨465836239,707788800,by decide,by decide⟩ : ℚ) (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7151_0_0v (fun _ => activeSpan131) n7151_0_0t6
private theorem n7151_0_0j7 : SpanFeatureComponent (atomOwner ⟨7151,by decide⟩) 131 (⟨465836239,707788800,by decide,by decide⟩ : ℚ) (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7151_0_0v (by simp) n7151_0_0t7
private theorem n7151_0_0j8 : SpanFeatureComponent (atomOwner ⟨7151,by decide⟩) 131 (⟨465836239,707788800,by decide,by decide⟩ : ℚ) (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7151_0_0v (by simp) n7151_0_0t8
private theorem n7151_0_0j9 : SpanFeatureComponent (atomOwner ⟨7151,by decide⟩) 131 (⟨465836239,707788800,by decide,by decide⟩ : ℚ) (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7151_0_0v (by simp) n7151_0_0t9
private theorem n7151_0_0j4 : SpanFeatureComponent (atomOwner ⟨7151,by decide⟩) 131 (⟨465836239,707788800,by decide,by decide⟩ : ℚ) (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7151_valid endpointValue7152_valid endpointPass7151_4
private theorem n7151_0_0j10 : SpanFeatureComponent (atomOwner ⟨7151,by decide⟩) 131 (⟨465836239,707788800,by decide,by decide⟩ : ℚ) (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7151_valid endpointValue7152_valid endpointPass7151_10
theorem atomReplay7151 : Numerics.SpanFeatureBounds (atomOwner ⟨7151,by decide⟩) (atomSpan ⟨7151,by decide⟩) (atomLeft ⟨7151,by decide⟩) (atomRight ⟨7151,by decide⟩) := by
  have hs : atomSpan ⟨7151,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7151,by decide⟩ = (⟨465836239,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7151,by decide⟩ = (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7151_0_0j0
  · exact n7151_0_0j1
  · exact n7151_0_0j2
  · exact n7151_0_0j3
  · exact n7151_0_0j4
  · exact n7151_0_0j5
  · exact n7151_0_0j6
  · exact n7151_0_0j7
  · exact n7151_0_0j8
  · exact n7151_0_0j9
  · exact n7151_0_0j10
private theorem n7152_0_0j0 : SpanFeatureComponent (atomOwner ⟨7152,by decide⟩) 131 (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7152_0_0v (by simp) n7152_0_0t0
private theorem n7152_0_0j1 : SpanFeatureComponent (atomOwner ⟨7152,by decide⟩) 131 (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7152_0_0v (by simp) n7152_0_0t1
private theorem n7152_0_0j2 : SpanFeatureComponent (atomOwner ⟨7152,by decide⟩) 131 (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7152_0_0v (by simp) n7152_0_0t2
private theorem n7152_0_0j3 : SpanFeatureComponent (atomOwner ⟨7152,by decide⟩) 131 (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7152_0_0v (by simp) n7152_0_0t3
private theorem n7152_0_0j5 : SpanFeatureComponent (atomOwner ⟨7152,by decide⟩) 131 (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7152_0_0v (by simp) n7152_0_0t5
private theorem n7152_0_0j6 : SpanFeatureComponent (atomOwner ⟨7152,by decide⟩) 131 (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7152_0_0v (fun _ => activeSpan131) n7152_0_0t6
private theorem n7152_0_0j7 : SpanFeatureComponent (atomOwner ⟨7152,by decide⟩) 131 (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7152_0_0v (by simp) n7152_0_0t7
private theorem n7152_0_0j8 : SpanFeatureComponent (atomOwner ⟨7152,by decide⟩) 131 (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7152_0_0v (by simp) n7152_0_0t8
private theorem n7152_0_0j9 : SpanFeatureComponent (atomOwner ⟨7152,by decide⟩) 131 (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7152_0_0v (by simp) n7152_0_0t9
private theorem n7152_0_0j4 : SpanFeatureComponent (atomOwner ⟨7152,by decide⟩) 131 (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7152_valid endpointValue7153_valid endpointPass7152_4
private theorem n7152_0_0j10 : SpanFeatureComponent (atomOwner ⟨7152,by decide⟩) 131 (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7152_valid endpointValue7153_valid endpointPass7152_10
theorem atomReplay7152 : Numerics.SpanFeatureBounds (atomOwner ⟨7152,by decide⟩) (atomSpan ⟨7152,by decide⟩) (atomLeft ⟨7152,by decide⟩) (atomRight ⟨7152,by decide⟩) := by
  have hs : atomSpan ⟨7152,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7152,by decide⟩ = (⟨1104220281,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7152,by decide⟩ = (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7152_0_0j0
  · exact n7152_0_0j1
  · exact n7152_0_0j2
  · exact n7152_0_0j3
  · exact n7152_0_0j4
  · exact n7152_0_0j5
  · exact n7152_0_0j6
  · exact n7152_0_0j7
  · exact n7152_0_0j8
  · exact n7152_0_0j9
  · exact n7152_0_0j10
private theorem n7153_0_0j0 : SpanFeatureComponent (atomOwner ⟨7153,by decide⟩) 131 (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7153_0_0v (by simp) n7153_0_0t0
private theorem n7153_0_0j1 : SpanFeatureComponent (atomOwner ⟨7153,by decide⟩) 131 (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7153_0_0v (by simp) n7153_0_0t1
private theorem n7153_0_0j2 : SpanFeatureComponent (atomOwner ⟨7153,by decide⟩) 131 (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7153_0_0v (by simp) n7153_0_0t2
private theorem n7153_0_0j3 : SpanFeatureComponent (atomOwner ⟨7153,by decide⟩) 131 (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7153_0_0v (by simp) n7153_0_0t3
private theorem n7153_0_0j5 : SpanFeatureComponent (atomOwner ⟨7153,by decide⟩) 131 (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7153_0_0v (by simp) n7153_0_0t5
private theorem n7153_0_0j6 : SpanFeatureComponent (atomOwner ⟨7153,by decide⟩) 131 (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7153_0_0v (fun _ => activeSpan131) n7153_0_0t6
private theorem n7153_0_0j7 : SpanFeatureComponent (atomOwner ⟨7153,by decide⟩) 131 (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7153_0_0v (by simp) n7153_0_0t7
private theorem n7153_0_0j8 : SpanFeatureComponent (atomOwner ⟨7153,by decide⟩) 131 (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7153_0_0v (by simp) n7153_0_0t8
private theorem n7153_0_0j9 : SpanFeatureComponent (atomOwner ⟨7153,by decide⟩) 131 (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7153_0_0v (by simp) n7153_0_0t9
private theorem n7153_0_0j4 : SpanFeatureComponent (atomOwner ⟨7153,by decide⟩) 131 (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7153_valid endpointValue7154_valid endpointPass7153_4
private theorem n7153_0_0j10 : SpanFeatureComponent (atomOwner ⟨7153,by decide⟩) 131 (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7153_valid endpointValue7154_valid endpointPass7153_10
theorem atomReplay7153 : Numerics.SpanFeatureBounds (atomOwner ⟨7153,by decide⟩) (atomSpan ⟨7153,by decide⟩) (atomLeft ⟨7153,by decide⟩) (atomRight ⟨7153,by decide⟩) := by
  have hs : atomSpan ⟨7153,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7153,by decide⟩ = (⟨3726796933,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7153,by decide⟩ = (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7153_0_0j0
  · exact n7153_0_0j1
  · exact n7153_0_0j2
  · exact n7153_0_0j3
  · exact n7153_0_0j4
  · exact n7153_0_0j5
  · exact n7153_0_0j6
  · exact n7153_0_0j7
  · exact n7153_0_0j8
  · exact n7153_0_0j9
  · exact n7153_0_0j10
private theorem n7154_0_0j0 : SpanFeatureComponent (atomOwner ⟨7154,by decide⟩) 131 (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) (⟨2156773,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7154_0_0v (by simp) n7154_0_0t0
private theorem n7154_0_0j1 : SpanFeatureComponent (atomOwner ⟨7154,by decide⟩) 131 (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) (⟨2156773,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7154_0_0v (by simp) n7154_0_0t1
private theorem n7154_0_0j2 : SpanFeatureComponent (atomOwner ⟨7154,by decide⟩) 131 (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) (⟨2156773,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7154_0_0v (by simp) n7154_0_0t2
private theorem n7154_0_0j3 : SpanFeatureComponent (atomOwner ⟨7154,by decide⟩) 131 (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) (⟨2156773,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7154_0_0v (by simp) n7154_0_0t3
private theorem n7154_0_0j5 : SpanFeatureComponent (atomOwner ⟨7154,by decide⟩) 131 (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) (⟨2156773,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7154_0_0v (by simp) n7154_0_0t5
private theorem n7154_0_0j6 : SpanFeatureComponent (atomOwner ⟨7154,by decide⟩) 131 (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) (⟨2156773,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7154_0_0v (fun _ => activeSpan131) n7154_0_0t6
private theorem n7154_0_0j7 : SpanFeatureComponent (atomOwner ⟨7154,by decide⟩) 131 (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) (⟨2156773,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7154_0_0v (by simp) n7154_0_0t7
private theorem n7154_0_0j8 : SpanFeatureComponent (atomOwner ⟨7154,by decide⟩) 131 (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) (⟨2156773,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7154_0_0v (by simp) n7154_0_0t8
private theorem n7154_0_0j9 : SpanFeatureComponent (atomOwner ⟨7154,by decide⟩) 131 (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) (⟨2156773,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7154_0_0v (by simp) n7154_0_0t9
private theorem n7154_0_0j4 : SpanFeatureComponent (atomOwner ⟨7154,by decide⟩) 131 (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) (⟨2156773,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7154_valid endpointValue7155_valid endpointPass7154_4
private theorem n7154_0_0j10 : SpanFeatureComponent (atomOwner ⟨7154,by decide⟩) 131 (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) (⟨2156773,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7154_valid endpointValue7155_valid endpointPass7154_10
theorem atomReplay7154 : Numerics.SpanFeatureBounds (atomOwner ⟨7154,by decide⟩) (atomSpan ⟨7154,by decide⟩) (atomLeft ⟨7154,by decide⟩) (atomRight ⟨7154,by decide⟩) := by
  have hs : atomSpan ⟨7154,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7154,by decide⟩ = (⟨29814802921,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7154,by decide⟩ = (⟨2156773,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7154_0_0j0
  · exact n7154_0_0j1
  · exact n7154_0_0j2
  · exact n7154_0_0j3
  · exact n7154_0_0j4
  · exact n7154_0_0j5
  · exact n7154_0_0j6
  · exact n7154_0_0j7
  · exact n7154_0_0j8
  · exact n7154_0_0j9
  · exact n7154_0_0j10
private theorem n7155_0_0j0 : SpanFeatureComponent (atomOwner ⟨7155,by decide⟩) 131 (⟨2156773,3276800,by decide,by decide⟩ : ℚ) (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7155_0_0v (by simp) n7155_0_0t0
private theorem n7155_0_0j1 : SpanFeatureComponent (atomOwner ⟨7155,by decide⟩) 131 (⟨2156773,3276800,by decide,by decide⟩ : ℚ) (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7155_0_0v (by simp) n7155_0_0t1
private theorem n7155_0_0j2 : SpanFeatureComponent (atomOwner ⟨7155,by decide⟩) 131 (⟨2156773,3276800,by decide,by decide⟩ : ℚ) (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7155_0_0v (by simp) n7155_0_0t2
private theorem n7155_0_0j3 : SpanFeatureComponent (atomOwner ⟨7155,by decide⟩) 131 (⟨2156773,3276800,by decide,by decide⟩ : ℚ) (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7155_0_0v (by simp) n7155_0_0t3
private theorem n7155_0_0j5 : SpanFeatureComponent (atomOwner ⟨7155,by decide⟩) 131 (⟨2156773,3276800,by decide,by decide⟩ : ℚ) (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7155_0_0v (by simp) n7155_0_0t5
private theorem n7155_0_0j6 : SpanFeatureComponent (atomOwner ⟨7155,by decide⟩) 131 (⟨2156773,3276800,by decide,by decide⟩ : ℚ) (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7155_0_0v (fun _ => activeSpan131) n7155_0_0t6
private theorem n7155_0_0j7 : SpanFeatureComponent (atomOwner ⟨7155,by decide⟩) 131 (⟨2156773,3276800,by decide,by decide⟩ : ℚ) (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7155_0_0v (by simp) n7155_0_0t7
private theorem n7155_0_0j8 : SpanFeatureComponent (atomOwner ⟨7155,by decide⟩) 131 (⟨2156773,3276800,by decide,by decide⟩ : ℚ) (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7155_0_0v (by simp) n7155_0_0t8
private theorem n7155_0_0j9 : SpanFeatureComponent (atomOwner ⟨7155,by decide⟩) 131 (⟨2156773,3276800,by decide,by decide⟩ : ℚ) (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7155_0_0v (by simp) n7155_0_0t9
private theorem n7155_0_0j4 : SpanFeatureComponent (atomOwner ⟨7155,by decide⟩) 131 (⟨2156773,3276800,by decide,by decide⟩ : ℚ) (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7155_valid endpointValue7156_valid endpointPass7155_4
private theorem n7155_0_0j10 : SpanFeatureComponent (atomOwner ⟨7155,by decide⟩) 131 (⟨2156773,3276800,by decide,by decide⟩ : ℚ) (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7155_valid endpointValue7156_valid endpointPass7155_10
theorem atomReplay7155 : Numerics.SpanFeatureBounds (atomOwner ⟨7155,by decide⟩) (atomSpan ⟨7155,by decide⟩) (atomLeft ⟨7155,by decide⟩) (atomRight ⟨7155,by decide⟩) := by
  have hs : atomSpan ⟨7155,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7155,by decide⟩ = (⟨2156773,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7155,by decide⟩ = (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7155_0_0j0
  · exact n7155_0_0j1
  · exact n7155_0_0j2
  · exact n7155_0_0j3
  · exact n7155_0_0j4
  · exact n7155_0_0j5
  · exact n7155_0_0j6
  · exact n7155_0_0j7
  · exact n7155_0_0j8
  · exact n7155_0_0j9
  · exact n7155_0_0j10
private theorem n7156_0_0j0 : SpanFeatureComponent (atomOwner ⟨7156,by decide⟩) 131 (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7156_0_0v (by simp) n7156_0_0t0
private theorem n7156_0_0j1 : SpanFeatureComponent (atomOwner ⟨7156,by decide⟩) 131 (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7156_0_0v (by simp) n7156_0_0t1
private theorem n7156_0_0j2 : SpanFeatureComponent (atomOwner ⟨7156,by decide⟩) 131 (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7156_0_0v (by simp) n7156_0_0t2
private theorem n7156_0_0j3 : SpanFeatureComponent (atomOwner ⟨7156,by decide⟩) 131 (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7156_0_0v (by simp) n7156_0_0t3
private theorem n7156_0_0j5 : SpanFeatureComponent (atomOwner ⟨7156,by decide⟩) 131 (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7156_0_0v (by simp) n7156_0_0t5
private theorem n7156_0_0j6 : SpanFeatureComponent (atomOwner ⟨7156,by decide⟩) 131 (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7156_0_0v (fun _ => activeSpan131) n7156_0_0t6
private theorem n7156_0_0j7 : SpanFeatureComponent (atomOwner ⟨7156,by decide⟩) 131 (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7156_0_0v (by simp) n7156_0_0t7
private theorem n7156_0_0j8 : SpanFeatureComponent (atomOwner ⟨7156,by decide⟩) 131 (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7156_0_0v (by simp) n7156_0_0t8
private theorem n7156_0_0j9 : SpanFeatureComponent (atomOwner ⟨7156,by decide⟩) 131 (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7156_0_0v (by simp) n7156_0_0t9
private theorem n7156_0_0j4 : SpanFeatureComponent (atomOwner ⟨7156,by decide⟩) 131 (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7156_valid endpointValue7157_valid endpointPass7156_4
private theorem n7156_0_0j10 : SpanFeatureComponent (atomOwner ⟨7156,by decide⟩) 131 (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7156_valid endpointValue7157_valid endpointPass7156_10
theorem atomReplay7156 : Numerics.SpanFeatureBounds (atomOwner ⟨7156,by decide⟩) (atomSpan ⟨7156,by decide⟩) (atomLeft ⟨7156,by decide⟩) (atomRight ⟨7156,by decide⟩) := by
  have hs : atomSpan ⟨7156,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7156,by decide⟩ = (⟨29815656551,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7156,by decide⟩ = (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7156_0_0j0
  · exact n7156_0_0j1
  · exact n7156_0_0j2
  · exact n7156_0_0j3
  · exact n7156_0_0j4
  · exact n7156_0_0j5
  · exact n7156_0_0j6
  · exact n7156_0_0j7
  · exact n7156_0_0j8
  · exact n7156_0_0j9
  · exact n7156_0_0j10
private theorem n7157_0_0j0 : SpanFeatureComponent (atomOwner ⟨7157,by decide⟩) 131 (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7157_0_0v (by simp) n7157_0_0t0
private theorem n7157_0_0j1 : SpanFeatureComponent (atomOwner ⟨7157,by decide⟩) 131 (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7157_0_0v (by simp) n7157_0_0t1
private theorem n7157_0_0j2 : SpanFeatureComponent (atomOwner ⟨7157,by decide⟩) 131 (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7157_0_0v (by simp) n7157_0_0t2
private theorem n7157_0_0j3 : SpanFeatureComponent (atomOwner ⟨7157,by decide⟩) 131 (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7157_0_0v (by simp) n7157_0_0t3
private theorem n7157_0_0j5 : SpanFeatureComponent (atomOwner ⟨7157,by decide⟩) 131 (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7157_0_0v (by simp) n7157_0_0t5
private theorem n7157_0_0j6 : SpanFeatureComponent (atomOwner ⟨7157,by decide⟩) 131 (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7157_0_0v (fun _ => activeSpan131) n7157_0_0t6
private theorem n7157_0_0j7 : SpanFeatureComponent (atomOwner ⟨7157,by decide⟩) 131 (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7157_0_0v (by simp) n7157_0_0t7
private theorem n7157_0_0j8 : SpanFeatureComponent (atomOwner ⟨7157,by decide⟩) 131 (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7157_0_0v (by simp) n7157_0_0t8
private theorem n7157_0_0j9 : SpanFeatureComponent (atomOwner ⟨7157,by decide⟩) 131 (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7157_0_0v (by simp) n7157_0_0t9
private theorem n7157_0_0j4 : SpanFeatureComponent (atomOwner ⟨7157,by decide⟩) 131 (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7157_valid endpointValue7158_valid endpointPass7157_4
private theorem n7157_0_0j10 : SpanFeatureComponent (atomOwner ⟨7157,by decide⟩) 131 (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7157_valid endpointValue7158_valid endpointPass7157_10
theorem atomReplay7157 : Numerics.SpanFeatureBounds (atomOwner ⟨7157,by decide⟩) (atomSpan ⟨7157,by decide⟩) (atomLeft ⟨7157,by decide⟩) (atomRight ⟨7157,by decide⟩) := by
  have hs : atomSpan ⟨7157,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7157,by decide⟩ = (⟨3727010339,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7157,by decide⟩ = (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7157_0_0j0
  · exact n7157_0_0j1
  · exact n7157_0_0j2
  · exact n7157_0_0j3
  · exact n7157_0_0j4
  · exact n7157_0_0j5
  · exact n7157_0_0j6
  · exact n7157_0_0j7
  · exact n7157_0_0j8
  · exact n7157_0_0j9
  · exact n7157_0_0j10
private theorem n7158_0_0j0 : SpanFeatureComponent (atomOwner ⟨7158,by decide⟩) 131 (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) (⟨465889589,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7158_0_0v (by simp) n7158_0_0t0
private theorem n7158_0_0j1 : SpanFeatureComponent (atomOwner ⟨7158,by decide⟩) 131 (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) (⟨465889589,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7158_0_0v (by simp) n7158_0_0t1
private theorem n7158_0_0j2 : SpanFeatureComponent (atomOwner ⟨7158,by decide⟩) 131 (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) (⟨465889589,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7158_0_0v (by simp) n7158_0_0t2
private theorem n7158_0_0j3 : SpanFeatureComponent (atomOwner ⟨7158,by decide⟩) 131 (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) (⟨465889589,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7158_0_0v (by simp) n7158_0_0t3
private theorem n7158_0_0j5 : SpanFeatureComponent (atomOwner ⟨7158,by decide⟩) 131 (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) (⟨465889589,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7158_0_0v (by simp) n7158_0_0t5
private theorem n7158_0_0j6 : SpanFeatureComponent (atomOwner ⟨7158,by decide⟩) 131 (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) (⟨465889589,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7158_0_0v (fun _ => activeSpan131) n7158_0_0t6
private theorem n7158_0_0j7 : SpanFeatureComponent (atomOwner ⟨7158,by decide⟩) 131 (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) (⟨465889589,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7158_0_0v (by simp) n7158_0_0t7
private theorem n7158_0_0j8 : SpanFeatureComponent (atomOwner ⟨7158,by decide⟩) 131 (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) (⟨465889589,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7158_0_0v (by simp) n7158_0_0t8
private theorem n7158_0_0j9 : SpanFeatureComponent (atomOwner ⟨7158,by decide⟩) 131 (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) (⟨465889589,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7158_0_0v (by simp) n7158_0_0t9
private theorem n7158_0_0j4 : SpanFeatureComponent (atomOwner ⟨7158,by decide⟩) 131 (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) (⟨465889589,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7158_valid endpointValue7159_valid endpointPass7158_4
private theorem n7158_0_0j10 : SpanFeatureComponent (atomOwner ⟨7158,by decide⟩) 131 (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) (⟨465889589,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7158_valid endpointValue7159_valid endpointPass7158_10
theorem atomReplay7158 : Numerics.SpanFeatureBounds (atomOwner ⟨7158,by decide⟩) (atomSpan ⟨7158,by decide⟩) (atomLeft ⟨7158,by decide⟩) (atomRight ⟨7158,by decide⟩) := by
  have hs : atomSpan ⟨7158,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7158,by decide⟩ = (⟨1104315127,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7158,by decide⟩ = (⟨465889589,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7158_0_0j0
  · exact n7158_0_0j1
  · exact n7158_0_0j2
  · exact n7158_0_0j3
  · exact n7158_0_0j4
  · exact n7158_0_0j5
  · exact n7158_0_0j6
  · exact n7158_0_0j7
  · exact n7158_0_0j8
  · exact n7158_0_0j9
  · exact n7158_0_0j10
private theorem n7159_0_0j0 : SpanFeatureComponent (atomOwner ⟨7159,by decide⟩) 131 (⟨465889589,707788800,by decide,by decide⟩ : ℚ) (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7159_0_0v (by simp) n7159_0_0t0
private theorem n7159_0_0j1 : SpanFeatureComponent (atomOwner ⟨7159,by decide⟩) 131 (⟨465889589,707788800,by decide,by decide⟩ : ℚ) (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7159_0_0v (by simp) n7159_0_0t1
private theorem n7159_0_0j2 : SpanFeatureComponent (atomOwner ⟨7159,by decide⟩) 131 (⟨465889589,707788800,by decide,by decide⟩ : ℚ) (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7159_0_0v (by simp) n7159_0_0t2
private theorem n7159_0_0j3 : SpanFeatureComponent (atomOwner ⟨7159,by decide⟩) 131 (⟨465889589,707788800,by decide,by decide⟩ : ℚ) (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7159_0_0v (by simp) n7159_0_0t3
private theorem n7159_0_0j5 : SpanFeatureComponent (atomOwner ⟨7159,by decide⟩) 131 (⟨465889589,707788800,by decide,by decide⟩ : ℚ) (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7159_0_0v (by simp) n7159_0_0t5
private theorem n7159_0_0j6 : SpanFeatureComponent (atomOwner ⟨7159,by decide⟩) 131 (⟨465889589,707788800,by decide,by decide⟩ : ℚ) (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7159_0_0v (fun _ => activeSpan131) n7159_0_0t6
private theorem n7159_0_0j7 : SpanFeatureComponent (atomOwner ⟨7159,by decide⟩) 131 (⟨465889589,707788800,by decide,by decide⟩ : ℚ) (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7159_0_0v (by simp) n7159_0_0t7
private theorem n7159_0_0j8 : SpanFeatureComponent (atomOwner ⟨7159,by decide⟩) 131 (⟨465889589,707788800,by decide,by decide⟩ : ℚ) (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7159_0_0v (by simp) n7159_0_0t8
private theorem n7159_0_0j9 : SpanFeatureComponent (atomOwner ⟨7159,by decide⟩) 131 (⟨465889589,707788800,by decide,by decide⟩ : ℚ) (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7159_0_0v (by simp) n7159_0_0t9
private theorem n7159_0_0j4 : SpanFeatureComponent (atomOwner ⟨7159,by decide⟩) 131 (⟨465889589,707788800,by decide,by decide⟩ : ℚ) (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7159_valid endpointValue7160_valid endpointPass7159_4
private theorem n7159_0_0j10 : SpanFeatureComponent (atomOwner ⟨7159,by decide⟩) 131 (⟨465889589,707788800,by decide,by decide⟩ : ℚ) (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7159_valid endpointValue7160_valid endpointPass7159_10
theorem atomReplay7159 : Numerics.SpanFeatureBounds (atomOwner ⟨7159,by decide⟩) (atomSpan ⟨7159,by decide⟩) (atomLeft ⟨7159,by decide⟩) (atomRight ⟨7159,by decide⟩) := by
  have hs : atomSpan ⟨7159,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7159,by decide⟩ = (⟨465889589,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7159,by decide⟩ = (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7159_0_0j0
  · exact n7159_0_0j1
  · exact n7159_0_0j2
  · exact n7159_0_0j3
  · exact n7159_0_0j4
  · exact n7159_0_0j5
  · exact n7159_0_0j6
  · exact n7159_0_0j7
  · exact n7159_0_0j8
  · exact n7159_0_0j9
  · exact n7159_0_0j10
private theorem n7160_0_0j0 : SpanFeatureComponent (atomOwner ⟨7160,by decide⟩) 131 (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) (⟨138045291,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7160_0_0v (by simp) n7160_0_0t0
private theorem n7160_0_0j1 : SpanFeatureComponent (atomOwner ⟨7160,by decide⟩) 131 (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) (⟨138045291,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7160_0_0v (by simp) n7160_0_0t1
private theorem n7160_0_0j2 : SpanFeatureComponent (atomOwner ⟨7160,by decide⟩) 131 (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) (⟨138045291,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7160_0_0v (by simp) n7160_0_0t2
private theorem n7160_0_0j3 : SpanFeatureComponent (atomOwner ⟨7160,by decide⟩) 131 (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) (⟨138045291,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7160_0_0v (by simp) n7160_0_0t3
private theorem n7160_0_0j5 : SpanFeatureComponent (atomOwner ⟨7160,by decide⟩) 131 (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) (⟨138045291,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7160_0_0v (by simp) n7160_0_0t5
private theorem n7160_0_0j6 : SpanFeatureComponent (atomOwner ⟨7160,by decide⟩) 131 (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) (⟨138045291,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7160_0_0v (fun _ => activeSpan131) n7160_0_0t6
private theorem n7160_0_0j7 : SpanFeatureComponent (atomOwner ⟨7160,by decide⟩) 131 (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) (⟨138045291,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7160_0_0v (by simp) n7160_0_0t7
private theorem n7160_0_0j8 : SpanFeatureComponent (atomOwner ⟨7160,by decide⟩) 131 (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) (⟨138045291,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7160_0_0v (by simp) n7160_0_0t8
private theorem n7160_0_0j9 : SpanFeatureComponent (atomOwner ⟨7160,by decide⟩) 131 (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) (⟨138045291,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7160_0_0v (by simp) n7160_0_0t9
private theorem n7160_0_0j4 : SpanFeatureComponent (atomOwner ⟨7160,by decide⟩) 131 (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) (⟨138045291,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7160_valid endpointValue7161_valid endpointPass7160_4
private theorem n7160_0_0j10 : SpanFeatureComponent (atomOwner ⟨7160,by decide⟩) 131 (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) (⟨138045291,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7160_valid endpointValue7161_valid endpointPass7160_10
theorem atomReplay7160 : Numerics.SpanFeatureBounds (atomOwner ⟨7160,by decide⟩) (atomSpan ⟨7160,by decide⟩) (atomLeft ⟨7160,by decide⟩) (atomRight ⟨7160,by decide⟩) := by
  have hs : atomSpan ⟨7160,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7160,by decide⟩ = (⟨29817358507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7160,by decide⟩ = (⟨138045291,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7160_0_0j0
  · exact n7160_0_0j1
  · exact n7160_0_0j2
  · exact n7160_0_0j3
  · exact n7160_0_0j4
  · exact n7160_0_0j5
  · exact n7160_0_0j6
  · exact n7160_0_0j7
  · exact n7160_0_0j8
  · exact n7160_0_0j9
  · exact n7160_0_0j10
private theorem n7161_0_0j0 : SpanFeatureComponent (atomOwner ⟨7161,by decide⟩) 131 (⟨138045291,209715200,by decide,by decide⟩ : ℚ) (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7161_0_0v (by simp) n7161_0_0t0
private theorem n7161_0_0j1 : SpanFeatureComponent (atomOwner ⟨7161,by decide⟩) 131 (⟨138045291,209715200,by decide,by decide⟩ : ℚ) (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7161_0_0v (by simp) n7161_0_0t1
private theorem n7161_0_0j2 : SpanFeatureComponent (atomOwner ⟨7161,by decide⟩) 131 (⟨138045291,209715200,by decide,by decide⟩ : ℚ) (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7161_0_0v (by simp) n7161_0_0t2
private theorem n7161_0_0j3 : SpanFeatureComponent (atomOwner ⟨7161,by decide⟩) 131 (⟨138045291,209715200,by decide,by decide⟩ : ℚ) (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7161_0_0v (by simp) n7161_0_0t3
private theorem n7161_0_0j5 : SpanFeatureComponent (atomOwner ⟨7161,by decide⟩) 131 (⟨138045291,209715200,by decide,by decide⟩ : ℚ) (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7161_0_0v (by simp) n7161_0_0t5
private theorem n7161_0_0j6 : SpanFeatureComponent (atomOwner ⟨7161,by decide⟩) 131 (⟨138045291,209715200,by decide,by decide⟩ : ℚ) (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7161_0_0v (fun _ => activeSpan131) n7161_0_0t6
private theorem n7161_0_0j7 : SpanFeatureComponent (atomOwner ⟨7161,by decide⟩) 131 (⟨138045291,209715200,by decide,by decide⟩ : ℚ) (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7161_0_0v (by simp) n7161_0_0t7
private theorem n7161_0_0j8 : SpanFeatureComponent (atomOwner ⟨7161,by decide⟩) 131 (⟨138045291,209715200,by decide,by decide⟩ : ℚ) (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7161_0_0v (by simp) n7161_0_0t8
private theorem n7161_0_0j9 : SpanFeatureComponent (atomOwner ⟨7161,by decide⟩) 131 (⟨138045291,209715200,by decide,by decide⟩ : ℚ) (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7161_0_0v (by simp) n7161_0_0t9
private theorem n7161_0_0j4 : SpanFeatureComponent (atomOwner ⟨7161,by decide⟩) 131 (⟨138045291,209715200,by decide,by decide⟩ : ℚ) (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7161_valid endpointValue7162_valid endpointPass7161_4
private theorem n7161_0_0j10 : SpanFeatureComponent (atomOwner ⟨7161,by decide⟩) 131 (⟨138045291,209715200,by decide,by decide⟩ : ℚ) (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7161_valid endpointValue7162_valid endpointPass7161_10
theorem atomReplay7161 : Numerics.SpanFeatureBounds (atomOwner ⟨7161,by decide⟩) (atomSpan ⟨7161,by decide⟩) (atomLeft ⟨7161,by decide⟩) (atomRight ⟨7161,by decide⟩) := by
  have hs : atomSpan ⟨7161,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7161,by decide⟩ = (⟨138045291,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7161,by decide⟩ = (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7161_0_0j0
  · exact n7161_0_0j1
  · exact n7161_0_0j2
  · exact n7161_0_0j3
  · exact n7161_0_0j4
  · exact n7161_0_0j5
  · exact n7161_0_0j6
  · exact n7161_0_0j7
  · exact n7161_0_0j8
  · exact n7161_0_0j9
  · exact n7161_0_0j10
private theorem n7162_0_0j0 : SpanFeatureComponent (atomOwner ⟨7162,by decide⟩) 131 (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) (⟨7279939,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7162_0_0v (by simp) n7162_0_0t0
private theorem n7162_0_0j1 : SpanFeatureComponent (atomOwner ⟨7162,by decide⟩) 131 (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) (⟨7279939,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7162_0_0v (by simp) n7162_0_0t1
private theorem n7162_0_0j2 : SpanFeatureComponent (atomOwner ⟨7162,by decide⟩) 131 (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) (⟨7279939,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7162_0_0v (by simp) n7162_0_0t2
private theorem n7162_0_0j3 : SpanFeatureComponent (atomOwner ⟨7162,by decide⟩) 131 (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) (⟨7279939,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7162_0_0v (by simp) n7162_0_0t3
private theorem n7162_0_0j5 : SpanFeatureComponent (atomOwner ⟨7162,by decide⟩) 131 (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) (⟨7279939,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7162_0_0v (by simp) n7162_0_0t5
private theorem n7162_0_0j6 : SpanFeatureComponent (atomOwner ⟨7162,by decide⟩) 131 (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) (⟨7279939,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7162_0_0v (fun _ => activeSpan131) n7162_0_0t6
private theorem n7162_0_0j7 : SpanFeatureComponent (atomOwner ⟨7162,by decide⟩) 131 (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) (⟨7279939,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7162_0_0v (by simp) n7162_0_0t7
private theorem n7162_0_0j8 : SpanFeatureComponent (atomOwner ⟨7162,by decide⟩) 131 (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) (⟨7279939,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7162_0_0v (by simp) n7162_0_0t8
private theorem n7162_0_0j9 : SpanFeatureComponent (atomOwner ⟨7162,by decide⟩) 131 (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) (⟨7279939,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7162_0_0v (by simp) n7162_0_0t9
private theorem n7162_0_0j4 : SpanFeatureComponent (atomOwner ⟨7162,by decide⟩) 131 (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) (⟨7279939,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7162_valid endpointValue7163_valid endpointPass7162_4
private theorem n7162_0_0j10 : SpanFeatureComponent (atomOwner ⟨7162,by decide⟩) 131 (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) (⟨7279939,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7162_valid endpointValue7163_valid endpointPass7162_10
theorem atomReplay7162 : Numerics.SpanFeatureBounds (atomOwner ⟨7162,by decide⟩) (atomSpan ⟨7162,by decide⟩) (atomLeft ⟨7162,by decide⟩) (atomRight ⟨7162,by decide⟩) := by
  have hs : atomSpan ⟨7162,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7162,by decide⟩ = (⟨29818206737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7162,by decide⟩ = (⟨7279939,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7162_0_0j0
  · exact n7162_0_0j1
  · exact n7162_0_0j2
  · exact n7162_0_0j3
  · exact n7162_0_0j4
  · exact n7162_0_0j5
  · exact n7162_0_0j6
  · exact n7162_0_0j7
  · exact n7162_0_0j8
  · exact n7162_0_0j9
  · exact n7162_0_0j10
private theorem n7163_0_0j0 : SpanFeatureComponent (atomOwner ⟨7163,by decide⟩) 131 (⟨7279939,11059200,by decide,by decide⟩ : ℚ) (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7163_0_0v (by simp) n7163_0_0t0
private theorem n7163_0_0j1 : SpanFeatureComponent (atomOwner ⟨7163,by decide⟩) 131 (⟨7279939,11059200,by decide,by decide⟩ : ℚ) (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7163_0_0v (by simp) n7163_0_0t1
private theorem n7163_0_0j2 : SpanFeatureComponent (atomOwner ⟨7163,by decide⟩) 131 (⟨7279939,11059200,by decide,by decide⟩ : ℚ) (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7163_0_0v (by simp) n7163_0_0t2
private theorem n7163_0_0j3 : SpanFeatureComponent (atomOwner ⟨7163,by decide⟩) 131 (⟨7279939,11059200,by decide,by decide⟩ : ℚ) (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7163_0_0v (by simp) n7163_0_0t3
private theorem n7163_0_0j5 : SpanFeatureComponent (atomOwner ⟨7163,by decide⟩) 131 (⟨7279939,11059200,by decide,by decide⟩ : ℚ) (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7163_0_0v (by simp) n7163_0_0t5
private theorem n7163_0_0j6 : SpanFeatureComponent (atomOwner ⟨7163,by decide⟩) 131 (⟨7279939,11059200,by decide,by decide⟩ : ℚ) (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7163_0_0v (fun _ => activeSpan131) n7163_0_0t6
private theorem n7163_0_0j7 : SpanFeatureComponent (atomOwner ⟨7163,by decide⟩) 131 (⟨7279939,11059200,by decide,by decide⟩ : ℚ) (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7163_0_0v (by simp) n7163_0_0t7
private theorem n7163_0_0j8 : SpanFeatureComponent (atomOwner ⟨7163,by decide⟩) 131 (⟨7279939,11059200,by decide,by decide⟩ : ℚ) (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7163_0_0v (by simp) n7163_0_0t8
private theorem n7163_0_0j9 : SpanFeatureComponent (atomOwner ⟨7163,by decide⟩) 131 (⟨7279939,11059200,by decide,by decide⟩ : ℚ) (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7163_0_0v (by simp) n7163_0_0t9
private theorem n7163_0_0j4 : SpanFeatureComponent (atomOwner ⟨7163,by decide⟩) 131 (⟨7279939,11059200,by decide,by decide⟩ : ℚ) (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7163_valid endpointValue7164_valid endpointPass7163_4
private theorem n7163_0_0j10 : SpanFeatureComponent (atomOwner ⟨7163,by decide⟩) 131 (⟨7279939,11059200,by decide,by decide⟩ : ℚ) (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7163_valid endpointValue7164_valid endpointPass7163_10
theorem atomReplay7163 : Numerics.SpanFeatureBounds (atomOwner ⟨7163,by decide⟩) (atomSpan ⟨7163,by decide⟩) (atomLeft ⟨7163,by decide⟩) (atomRight ⟨7163,by decide⟩) := by
  have hs : atomSpan ⟨7163,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7163,by decide⟩ = (⟨7279939,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7163,by decide⟩ = (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7163_0_0j0
  · exact n7163_0_0j1
  · exact n7163_0_0j2
  · exact n7163_0_0j3
  · exact n7163_0_0j4
  · exact n7163_0_0j5
  · exact n7163_0_0j6
  · exact n7163_0_0j7
  · exact n7163_0_0j8
  · exact n7163_0_0j9
  · exact n7163_0_0j10
private theorem n7164_0_0j0 : SpanFeatureComponent (atomOwner ⟨7164,by decide⟩) 131 (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7164_0_0v (by simp) n7164_0_0t0
private theorem n7164_0_0j1 : SpanFeatureComponent (atomOwner ⟨7164,by decide⟩) 131 (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7164_0_0v (by simp) n7164_0_0t1
private theorem n7164_0_0j2 : SpanFeatureComponent (atomOwner ⟨7164,by decide⟩) 131 (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7164_0_0v (by simp) n7164_0_0t2
private theorem n7164_0_0j3 : SpanFeatureComponent (atomOwner ⟨7164,by decide⟩) 131 (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7164_0_0v (by simp) n7164_0_0t3
private theorem n7164_0_0j5 : SpanFeatureComponent (atomOwner ⟨7164,by decide⟩) 131 (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7164_0_0v (by simp) n7164_0_0t5
private theorem n7164_0_0j6 : SpanFeatureComponent (atomOwner ⟨7164,by decide⟩) 131 (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7164_0_0v (fun _ => activeSpan131) n7164_0_0t6
private theorem n7164_0_0j7 : SpanFeatureComponent (atomOwner ⟨7164,by decide⟩) 131 (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7164_0_0v (by simp) n7164_0_0t7
private theorem n7164_0_0j8 : SpanFeatureComponent (atomOwner ⟨7164,by decide⟩) 131 (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7164_0_0v (by simp) n7164_0_0t8
private theorem n7164_0_0j9 : SpanFeatureComponent (atomOwner ⟨7164,by decide⟩) 131 (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7164_0_0v (by simp) n7164_0_0t9
private theorem n7164_0_0j4 : SpanFeatureComponent (atomOwner ⟨7164,by decide⟩) 131 (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7164_valid endpointValue7165_valid endpointPass7164_4
private theorem n7164_0_0j10 : SpanFeatureComponent (atomOwner ⟨7164,by decide⟩) 131 (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7164_valid endpointValue7165_valid endpointPass7164_10
theorem atomReplay7164 : Numerics.SpanFeatureBounds (atomOwner ⟨7164,by decide⟩) (atomSpan ⟨7164,by decide⟩) (atomLeft ⟨7164,by decide⟩) (atomRight ⟨7164,by decide⟩) := by
  have hs : atomSpan ⟨7164,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7164,by decide⟩ = (⟨1104409373,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7164,by decide⟩ = (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7164_0_0j0
  · exact n7164_0_0j1
  · exact n7164_0_0j2
  · exact n7164_0_0j3
  · exact n7164_0_0j4
  · exact n7164_0_0j5
  · exact n7164_0_0j6
  · exact n7164_0_0j7
  · exact n7164_0_0j8
  · exact n7164_0_0j9
  · exact n7164_0_0j10
private theorem n7165_0_0j0 : SpanFeatureComponent (atomOwner ⟨7165,by decide⟩) 131 (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7165_0_0v (by simp) n7165_0_0t0
private theorem n7165_0_0j1 : SpanFeatureComponent (atomOwner ⟨7165,by decide⟩) 131 (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7165_0_0v (by simp) n7165_0_0t1
private theorem n7165_0_0j2 : SpanFeatureComponent (atomOwner ⟨7165,by decide⟩) 131 (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7165_0_0v (by simp) n7165_0_0t2
private theorem n7165_0_0j3 : SpanFeatureComponent (atomOwner ⟨7165,by decide⟩) 131 (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7165_0_0v (by simp) n7165_0_0t3
private theorem n7165_0_0j5 : SpanFeatureComponent (atomOwner ⟨7165,by decide⟩) 131 (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7165_0_0v (by simp) n7165_0_0t5
private theorem n7165_0_0j6 : SpanFeatureComponent (atomOwner ⟨7165,by decide⟩) 131 (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7165_0_0v (fun _ => activeSpan131) n7165_0_0t6
private theorem n7165_0_0j7 : SpanFeatureComponent (atomOwner ⟨7165,by decide⟩) 131 (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7165_0_0v (by simp) n7165_0_0t7
private theorem n7165_0_0j8 : SpanFeatureComponent (atomOwner ⟨7165,by decide⟩) 131 (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7165_0_0v (by simp) n7165_0_0t8
private theorem n7165_0_0j9 : SpanFeatureComponent (atomOwner ⟨7165,by decide⟩) 131 (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7165_0_0v (by simp) n7165_0_0t9
private theorem n7165_0_0j4 : SpanFeatureComponent (atomOwner ⟨7165,by decide⟩) 131 (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7165_valid endpointValue7166_valid endpointPass7165_4
private theorem n7165_0_0j10 : SpanFeatureComponent (atomOwner ⟨7165,by decide⟩) 131 (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7165_valid endpointValue7166_valid endpointPass7165_10
theorem atomReplay7165 : Numerics.SpanFeatureBounds (atomOwner ⟨7165,by decide⟩) (atomSpan ⟨7165,by decide⟩) (atomLeft ⟨7165,by decide⟩) (atomRight ⟨7165,by decide⟩) := by
  have hs : atomSpan ⟨7165,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7165,by decide⟩ = (⟨3727434439,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7165,by decide⟩ = (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7165_0_0j0
  · exact n7165_0_0j1
  · exact n7165_0_0j2
  · exact n7165_0_0j3
  · exact n7165_0_0j4
  · exact n7165_0_0j5
  · exact n7165_0_0j6
  · exact n7165_0_0j7
  · exact n7165_0_0j8
  · exact n7165_0_0j9
  · exact n7165_0_0j10
private theorem n7166_0_0j0 : SpanFeatureComponent (atomOwner ⟨7166,by decide⟩) 131 (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) (⟨17257129,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7166_0_0v (by simp) n7166_0_0t0
private theorem n7166_0_0j1 : SpanFeatureComponent (atomOwner ⟨7166,by decide⟩) 131 (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) (⟨17257129,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7166_0_0v (by simp) n7166_0_0t1
private theorem n7166_0_0j2 : SpanFeatureComponent (atomOwner ⟨7166,by decide⟩) 131 (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) (⟨17257129,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7166_0_0v (by simp) n7166_0_0t2
private theorem n7166_0_0j3 : SpanFeatureComponent (atomOwner ⟨7166,by decide⟩) 131 (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) (⟨17257129,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7166_0_0v (by simp) n7166_0_0t3
private theorem n7166_0_0j5 : SpanFeatureComponent (atomOwner ⟨7166,by decide⟩) 131 (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) (⟨17257129,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7166_0_0v (by simp) n7166_0_0t5
private theorem n7166_0_0j6 : SpanFeatureComponent (atomOwner ⟨7166,by decide⟩) 131 (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) (⟨17257129,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7166_0_0v (fun _ => activeSpan131) n7166_0_0t6
private theorem n7166_0_0j7 : SpanFeatureComponent (atomOwner ⟨7166,by decide⟩) 131 (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) (⟨17257129,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7166_0_0v (by simp) n7166_0_0t7
private theorem n7166_0_0j8 : SpanFeatureComponent (atomOwner ⟨7166,by decide⟩) 131 (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) (⟨17257129,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7166_0_0v (by simp) n7166_0_0t8
private theorem n7166_0_0j9 : SpanFeatureComponent (atomOwner ⟨7166,by decide⟩) 131 (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) (⟨17257129,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7166_0_0v (by simp) n7166_0_0t9
private theorem n7166_0_0j4 : SpanFeatureComponent (atomOwner ⟨7166,by decide⟩) 131 (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) (⟨17257129,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7166_valid endpointValue7167_valid endpointPass7166_4
private theorem n7166_0_0j10 : SpanFeatureComponent (atomOwner ⟨7166,by decide⟩) 131 (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) (⟨17257129,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7166_valid endpointValue7167_valid endpointPass7166_10
theorem atomReplay7166 : Numerics.SpanFeatureBounds (atomOwner ⟨7166,by decide⟩) (atomSpan ⟨7166,by decide⟩) (atomLeft ⟨7166,by decide⟩) (atomRight ⟨7166,by decide⟩) := by
  have hs : atomSpan ⟨7166,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7166,by decide⟩ = (⟨29819897461,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7166,by decide⟩ = (⟨17257129,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7166_0_0j0
  · exact n7166_0_0j1
  · exact n7166_0_0j2
  · exact n7166_0_0j3
  · exact n7166_0_0j4
  · exact n7166_0_0j5
  · exact n7166_0_0j6
  · exact n7166_0_0j7
  · exact n7166_0_0j8
  · exact n7166_0_0j9
  · exact n7166_0_0j10
private theorem n7167_0_0j0 : SpanFeatureComponent (atomOwner ⟨7167,by decide⟩) 131 (⟨17257129,26214400,by decide,by decide⟩ : ℚ) (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7167_0_0v (by simp) n7167_0_0t0
private theorem n7167_0_0j1 : SpanFeatureComponent (atomOwner ⟨7167,by decide⟩) 131 (⟨17257129,26214400,by decide,by decide⟩ : ℚ) (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7167_0_0v (by simp) n7167_0_0t1
private theorem n7167_0_0j2 : SpanFeatureComponent (atomOwner ⟨7167,by decide⟩) 131 (⟨17257129,26214400,by decide,by decide⟩ : ℚ) (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7167_0_0v (by simp) n7167_0_0t2
private theorem n7167_0_0j3 : SpanFeatureComponent (atomOwner ⟨7167,by decide⟩) 131 (⟨17257129,26214400,by decide,by decide⟩ : ℚ) (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7167_0_0v (by simp) n7167_0_0t3
private theorem n7167_0_0j5 : SpanFeatureComponent (atomOwner ⟨7167,by decide⟩) 131 (⟨17257129,26214400,by decide,by decide⟩ : ℚ) (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7167_0_0v (by simp) n7167_0_0t5
private theorem n7167_0_0j6 : SpanFeatureComponent (atomOwner ⟨7167,by decide⟩) 131 (⟨17257129,26214400,by decide,by decide⟩ : ℚ) (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7167_0_0v (fun _ => activeSpan131) n7167_0_0t6
private theorem n7167_0_0j7 : SpanFeatureComponent (atomOwner ⟨7167,by decide⟩) 131 (⟨17257129,26214400,by decide,by decide⟩ : ℚ) (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7167_0_0v (by simp) n7167_0_0t7
private theorem n7167_0_0j8 : SpanFeatureComponent (atomOwner ⟨7167,by decide⟩) 131 (⟨17257129,26214400,by decide,by decide⟩ : ℚ) (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7167_0_0v (by simp) n7167_0_0t8
private theorem n7167_0_0j9 : SpanFeatureComponent (atomOwner ⟨7167,by decide⟩) 131 (⟨17257129,26214400,by decide,by decide⟩ : ℚ) (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7167_0_0v (by simp) n7167_0_0t9
private theorem n7167_0_0j4 : SpanFeatureComponent (atomOwner ⟨7167,by decide⟩) 131 (⟨17257129,26214400,by decide,by decide⟩ : ℚ) (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7167_valid endpointValue7168_valid endpointPass7167_4
private theorem n7167_0_0j10 : SpanFeatureComponent (atomOwner ⟨7167,by decide⟩) 131 (⟨17257129,26214400,by decide,by decide⟩ : ℚ) (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7167_valid endpointValue7168_valid endpointPass7167_10
theorem atomReplay7167 : Numerics.SpanFeatureBounds (atomOwner ⟨7167,by decide⟩) (atomSpan ⟨7167,by decide⟩) (atomLeft ⟨7167,by decide⟩) (atomRight ⟨7167,by decide⟩) := by
  have hs : atomSpan ⟨7167,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7167,by decide⟩ = (⟨17257129,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7167,by decide⟩ = (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7167_0_0j0
  · exact n7167_0_0j1
  · exact n7167_0_0j2
  · exact n7167_0_0j3
  · exact n7167_0_0j4
  · exact n7167_0_0j5
  · exact n7167_0_0j6
  · exact n7167_0_0j7
  · exact n7167_0_0j8
  · exact n7167_0_0j9
  · exact n7167_0_0j10

theorem replayPart223 : CoversIndices AtomReplayed 7136 7168 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7136 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7136
  · intro h
    exact atomReplay7137
  · intro h
    exact atomReplay7138
  · intro h
    exact atomReplay7139
  · intro h
    exact atomReplay7140
  · intro h
    exact atomReplay7141
  · intro h
    exact atomReplay7142
  · intro h
    exact atomReplay7143
  · intro h
    exact atomReplay7144
  · intro h
    exact atomReplay7145
  · intro h
    exact atomReplay7146
  · intro h
    exact atomReplay7147
  · intro h
    exact atomReplay7148
  · intro h
    exact atomReplay7149
  · intro h
    exact atomReplay7150
  · intro h
    exact atomReplay7151
  · intro h
    exact atomReplay7152
  · intro h
    exact atomReplay7153
  · intro h
    exact atomReplay7154
  · intro h
    exact atomReplay7155
  · intro h
    exact atomReplay7156
  · intro h
    exact atomReplay7157
  · intro h
    exact atomReplay7158
  · intro h
    exact atomReplay7159
  · intro h
    exact atomReplay7160
  · intro h
    exact atomReplay7161
  · intro h
    exact atomReplay7162
  · intro h
    exact atomReplay7163
  · intro h
    exact atomReplay7164
  · intro h
    exact atomReplay7165
  · intro h
    exact atomReplay7166
  · intro h
    exact atomReplay7167
end Frankl.CertificateFeature
