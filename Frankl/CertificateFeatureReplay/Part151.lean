import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part151
import Frankl.CertificateFeatureReplay.Part149
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4832_0_0j0 : SpanFeatureComponent (atomOwner ⟨4832,by decide⟩) 127 (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) (⟨214622263,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4832_0_0v (by simp) n4832_0_0t0
private theorem n4832_0_0j1 : SpanFeatureComponent (atomOwner ⟨4832,by decide⟩) 127 (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) (⟨214622263,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4832_0_0v (by simp) n4832_0_0t1
private theorem n4832_0_0j2 : SpanFeatureComponent (atomOwner ⟨4832,by decide⟩) 127 (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) (⟨214622263,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4832_0_0v (by simp) n4832_0_0t2
private theorem n4832_0_0j3 : SpanFeatureComponent (atomOwner ⟨4832,by decide⟩) 127 (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) (⟨214622263,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4832_0_0v (by simp) n4832_0_0t3
private theorem n4832_0_0j5 : SpanFeatureComponent (atomOwner ⟨4832,by decide⟩) 127 (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) (⟨214622263,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4832_0_0v (by simp) n4832_0_0t5
private theorem n4832_0_0j6 : SpanFeatureComponent (atomOwner ⟨4832,by decide⟩) 127 (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) (⟨214622263,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4832_0_0v (fun _ => activeSpan127) n4832_0_0t6
private theorem n4832_0_0j7 : SpanFeatureComponent (atomOwner ⟨4832,by decide⟩) 127 (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) (⟨214622263,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4832_0_0v (by simp) n4832_0_0t7
private theorem n4832_0_0j8 : SpanFeatureComponent (atomOwner ⟨4832,by decide⟩) 127 (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) (⟨214622263,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4832_0_0v (by simp) n4832_0_0t8
private theorem n4832_0_0j9 : SpanFeatureComponent (atomOwner ⟨4832,by decide⟩) 127 (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) (⟨214622263,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4832_0_0v (by simp) n4832_0_0t9
private theorem n4832_0_0j4 : SpanFeatureComponent (atomOwner ⟨4832,by decide⟩) 127 (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) (⟨214622263,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4832_valid endpointValue4833_valid endpointPass4832_4
private theorem n4832_0_0j10 : SpanFeatureComponent (atomOwner ⟨4832,by decide⟩) 127 (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) (⟨214622263,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4832_valid endpointValue4833_valid endpointPass4832_10
theorem atomReplay4832 : Numerics.SpanFeatureBounds (atomOwner ⟨4832,by decide⟩) (atomSpan ⟨4832,by decide⟩) (atomLeft ⟨4832,by decide⟩) (atomRight ⟨4832,by decide⟩) := by
  have hs : atomSpan ⟨4832,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4832,by decide⟩ = (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4832,by decide⟩ = (⟨214622263,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4832_0_0j0
  · exact n4832_0_0j1
  · exact n4832_0_0j2
  · exact n4832_0_0j3
  · exact n4832_0_0j4
  · exact n4832_0_0j5
  · exact n4832_0_0j6
  · exact n4832_0_0j7
  · exact n4832_0_0j8
  · exact n4832_0_0j9
  · exact n4832_0_0j10
private theorem n4833_0_0j0 : SpanFeatureComponent (atomOwner ⟨4833,by decide⟩) 127 (⟨214622263,335544320,by decide,by decide⟩ : ℚ) (⟨1727,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4833_0_0v (by simp) n4833_0_0t0
private theorem n4833_0_0j1 : SpanFeatureComponent (atomOwner ⟨4833,by decide⟩) 127 (⟨214622263,335544320,by decide,by decide⟩ : ℚ) (⟨1727,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4833_0_0v (by simp) n4833_0_0t1
private theorem n4833_0_0j2 : SpanFeatureComponent (atomOwner ⟨4833,by decide⟩) 127 (⟨214622263,335544320,by decide,by decide⟩ : ℚ) (⟨1727,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4833_0_0v (by simp) n4833_0_0t2
private theorem n4833_0_0j3 : SpanFeatureComponent (atomOwner ⟨4833,by decide⟩) 127 (⟨214622263,335544320,by decide,by decide⟩ : ℚ) (⟨1727,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4833_0_0v (by simp) n4833_0_0t3
private theorem n4833_0_0j5 : SpanFeatureComponent (atomOwner ⟨4833,by decide⟩) 127 (⟨214622263,335544320,by decide,by decide⟩ : ℚ) (⟨1727,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4833_0_0v (by simp) n4833_0_0t5
private theorem n4833_0_0j6 : SpanFeatureComponent (atomOwner ⟨4833,by decide⟩) 127 (⟨214622263,335544320,by decide,by decide⟩ : ℚ) (⟨1727,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4833_0_0v (fun _ => activeSpan127) n4833_0_0t6
private theorem n4833_0_0j7 : SpanFeatureComponent (atomOwner ⟨4833,by decide⟩) 127 (⟨214622263,335544320,by decide,by decide⟩ : ℚ) (⟨1727,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4833_0_0v (by simp) n4833_0_0t7
private theorem n4833_0_0j8 : SpanFeatureComponent (atomOwner ⟨4833,by decide⟩) 127 (⟨214622263,335544320,by decide,by decide⟩ : ℚ) (⟨1727,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4833_0_0v (by simp) n4833_0_0t8
private theorem n4833_0_0j9 : SpanFeatureComponent (atomOwner ⟨4833,by decide⟩) 127 (⟨214622263,335544320,by decide,by decide⟩ : ℚ) (⟨1727,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4833_0_0v (by simp) n4833_0_0t9
private theorem n4833_0_0j4 : SpanFeatureComponent (atomOwner ⟨4833,by decide⟩) 127 (⟨214622263,335544320,by decide,by decide⟩ : ℚ) (⟨1727,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4833_valid endpointValue4834_valid endpointPass4833_4
private theorem n4833_0_0j10 : SpanFeatureComponent (atomOwner ⟨4833,by decide⟩) 127 (⟨214622263,335544320,by decide,by decide⟩ : ℚ) (⟨1727,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4833_valid endpointValue4834_valid endpointPass4833_10
theorem atomReplay4833 : Numerics.SpanFeatureBounds (atomOwner ⟨4833,by decide⟩) (atomSpan ⟨4833,by decide⟩) (atomLeft ⟨4833,by decide⟩) (atomRight ⟨4833,by decide⟩) := by
  have hs : atomSpan ⟨4833,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4833,by decide⟩ = (⟨214622263,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4833,by decide⟩ = (⟨1727,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4833_0_0j0
  · exact n4833_0_0j1
  · exact n4833_0_0j2
  · exact n4833_0_0j3
  · exact n4833_0_0j4
  · exact n4833_0_0j5
  · exact n4833_0_0j6
  · exact n4833_0_0j7
  · exact n4833_0_0j8
  · exact n4833_0_0j9
  · exact n4833_0_0j10
private theorem n4834_0_0j0 : SpanFeatureComponent (atomOwner ⟨4834,by decide⟩) 127 (⟨1727,2700,by decide,by decide⟩ : ℚ) (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4834_0_0v (by simp) n4834_0_0t0
private theorem n4834_0_0j1 : SpanFeatureComponent (atomOwner ⟨4834,by decide⟩) 127 (⟨1727,2700,by decide,by decide⟩ : ℚ) (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4834_0_0v (by simp) n4834_0_0t1
private theorem n4834_0_0j2 : SpanFeatureComponent (atomOwner ⟨4834,by decide⟩) 127 (⟨1727,2700,by decide,by decide⟩ : ℚ) (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4834_0_0v (by simp) n4834_0_0t2
private theorem n4834_0_0j3 : SpanFeatureComponent (atomOwner ⟨4834,by decide⟩) 127 (⟨1727,2700,by decide,by decide⟩ : ℚ) (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4834_0_0v (by simp) n4834_0_0t3
private theorem n4834_0_0j5 : SpanFeatureComponent (atomOwner ⟨4834,by decide⟩) 127 (⟨1727,2700,by decide,by decide⟩ : ℚ) (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4834_0_0v (by simp) n4834_0_0t5
private theorem n4834_0_0j6 : SpanFeatureComponent (atomOwner ⟨4834,by decide⟩) 127 (⟨1727,2700,by decide,by decide⟩ : ℚ) (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4834_0_0v (fun _ => activeSpan127) n4834_0_0t6
private theorem n4834_0_0j7 : SpanFeatureComponent (atomOwner ⟨4834,by decide⟩) 127 (⟨1727,2700,by decide,by decide⟩ : ℚ) (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4834_0_0v (by simp) n4834_0_0t7
private theorem n4834_0_0j8 : SpanFeatureComponent (atomOwner ⟨4834,by decide⟩) 127 (⟨1727,2700,by decide,by decide⟩ : ℚ) (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4834_0_0v (by simp) n4834_0_0t8
private theorem n4834_0_0j9 : SpanFeatureComponent (atomOwner ⟨4834,by decide⟩) 127 (⟨1727,2700,by decide,by decide⟩ : ℚ) (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4834_0_0v (by simp) n4834_0_0t9
private theorem n4834_0_0j4 : SpanFeatureComponent (atomOwner ⟨4834,by decide⟩) 127 (⟨1727,2700,by decide,by decide⟩ : ℚ) (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4834_valid endpointValue4835_valid endpointPass4834_4
private theorem n4834_0_0j10 : SpanFeatureComponent (atomOwner ⟨4834,by decide⟩) 127 (⟨1727,2700,by decide,by decide⟩ : ℚ) (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4834_valid endpointValue4835_valid endpointPass4834_10
theorem atomReplay4834 : Numerics.SpanFeatureBounds (atomOwner ⟨4834,by decide⟩) (atomSpan ⟨4834,by decide⟩) (atomLeft ⟨4834,by decide⟩) (atomRight ⟨4834,by decide⟩) := by
  have hs : atomSpan ⟨4834,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4834,by decide⟩ = (⟨1727,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4834,by decide⟩ = (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4834_0_0j0
  · exact n4834_0_0j1
  · exact n4834_0_0j2
  · exact n4834_0_0j3
  · exact n4834_0_0j4
  · exact n4834_0_0j5
  · exact n4834_0_0j6
  · exact n4834_0_0j7
  · exact n4834_0_0j8
  · exact n4834_0_0j9
  · exact n4834_0_0j10
private theorem n4835_0_0j0 : SpanFeatureComponent (atomOwner ⟨4835,by decide⟩) 127 (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) (⟨134142317,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4835_0_0v (by simp) n4835_0_0t0
private theorem n4835_0_0j1 : SpanFeatureComponent (atomOwner ⟨4835,by decide⟩) 127 (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) (⟨134142317,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4835_0_0v (by simp) n4835_0_0t1
private theorem n4835_0_0j2 : SpanFeatureComponent (atomOwner ⟨4835,by decide⟩) 127 (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) (⟨134142317,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4835_0_0v (by simp) n4835_0_0t2
private theorem n4835_0_0j3 : SpanFeatureComponent (atomOwner ⟨4835,by decide⟩) 127 (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) (⟨134142317,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4835_0_0v (by simp) n4835_0_0t3
private theorem n4835_0_0j5 : SpanFeatureComponent (atomOwner ⟨4835,by decide⟩) 127 (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) (⟨134142317,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4835_0_0v (by simp) n4835_0_0t5
private theorem n4835_0_0j6 : SpanFeatureComponent (atomOwner ⟨4835,by decide⟩) 127 (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) (⟨134142317,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4835_0_0v (fun _ => activeSpan127) n4835_0_0t6
private theorem n4835_0_0j7 : SpanFeatureComponent (atomOwner ⟨4835,by decide⟩) 127 (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) (⟨134142317,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4835_0_0v (by simp) n4835_0_0t7
private theorem n4835_0_0j8 : SpanFeatureComponent (atomOwner ⟨4835,by decide⟩) 127 (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) (⟨134142317,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4835_0_0v (by simp) n4835_0_0t8
private theorem n4835_0_0j9 : SpanFeatureComponent (atomOwner ⟨4835,by decide⟩) 127 (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) (⟨134142317,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4835_0_0v (by simp) n4835_0_0t9
private theorem n4835_0_0j4 : SpanFeatureComponent (atomOwner ⟨4835,by decide⟩) 127 (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) (⟨134142317,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4835_valid endpointValue4836_valid endpointPass4835_4
private theorem n4835_0_0j10 : SpanFeatureComponent (atomOwner ⟨4835,by decide⟩) 127 (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) (⟨134142317,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4835_valid endpointValue4836_valid endpointPass4835_10
theorem atomReplay4835 : Numerics.SpanFeatureBounds (atomOwner ⟨4835,by decide⟩) (atomSpan ⟨4835,by decide⟩) (atomLeft ⟨4835,by decide⟩) (atomRight ⟨4835,by decide⟩) := by
  have hs : atomSpan ⟨4835,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4835,by decide⟩ = (⟨28974497023,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4835,by decide⟩ = (⟨134142317,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4835_0_0j0
  · exact n4835_0_0j1
  · exact n4835_0_0j2
  · exact n4835_0_0j3
  · exact n4835_0_0j4
  · exact n4835_0_0j5
  · exact n4835_0_0j6
  · exact n4835_0_0j7
  · exact n4835_0_0j8
  · exact n4835_0_0j9
  · exact n4835_0_0j10
private theorem n4836_0_0j0 : SpanFeatureComponent (atomOwner ⟨4836,by decide⟩) 127 (⟨134142317,209715200,by decide,by decide⟩ : ℚ) (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4836_0_0v (by simp) n4836_0_0t0
private theorem n4836_0_0j1 : SpanFeatureComponent (atomOwner ⟨4836,by decide⟩) 127 (⟨134142317,209715200,by decide,by decide⟩ : ℚ) (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4836_0_0v (by simp) n4836_0_0t1
private theorem n4836_0_0j2 : SpanFeatureComponent (atomOwner ⟨4836,by decide⟩) 127 (⟨134142317,209715200,by decide,by decide⟩ : ℚ) (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4836_0_0v (by simp) n4836_0_0t2
private theorem n4836_0_0j3 : SpanFeatureComponent (atomOwner ⟨4836,by decide⟩) 127 (⟨134142317,209715200,by decide,by decide⟩ : ℚ) (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4836_0_0v (by simp) n4836_0_0t3
private theorem n4836_0_0j5 : SpanFeatureComponent (atomOwner ⟨4836,by decide⟩) 127 (⟨134142317,209715200,by decide,by decide⟩ : ℚ) (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4836_0_0v (by simp) n4836_0_0t5
private theorem n4836_0_0j6 : SpanFeatureComponent (atomOwner ⟨4836,by decide⟩) 127 (⟨134142317,209715200,by decide,by decide⟩ : ℚ) (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4836_0_0v (fun _ => activeSpan127) n4836_0_0t6
private theorem n4836_0_0j7 : SpanFeatureComponent (atomOwner ⟨4836,by decide⟩) 127 (⟨134142317,209715200,by decide,by decide⟩ : ℚ) (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4836_0_0v (by simp) n4836_0_0t7
private theorem n4836_0_0j8 : SpanFeatureComponent (atomOwner ⟨4836,by decide⟩) 127 (⟨134142317,209715200,by decide,by decide⟩ : ℚ) (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4836_0_0v (by simp) n4836_0_0t8
private theorem n4836_0_0j9 : SpanFeatureComponent (atomOwner ⟨4836,by decide⟩) 127 (⟨134142317,209715200,by decide,by decide⟩ : ℚ) (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4836_0_0v (by simp) n4836_0_0t9
private theorem n4836_0_0j4 : SpanFeatureComponent (atomOwner ⟨4836,by decide⟩) 127 (⟨134142317,209715200,by decide,by decide⟩ : ℚ) (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4836_valid endpointValue4837_valid endpointPass4836_4
private theorem n4836_0_0j10 : SpanFeatureComponent (atomOwner ⟨4836,by decide⟩) 127 (⟨134142317,209715200,by decide,by decide⟩ : ℚ) (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4836_valid endpointValue4837_valid endpointPass4836_10
theorem atomReplay4836 : Numerics.SpanFeatureBounds (atomOwner ⟨4836,by decide⟩) (atomSpan ⟨4836,by decide⟩) (atomLeft ⟨4836,by decide⟩) (atomRight ⟨4836,by decide⟩) := by
  have hs : atomSpan ⟨4836,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4836,by decide⟩ = (⟨134142317,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4836,by decide⟩ = (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4836_0_0j0
  · exact n4836_0_0j1
  · exact n4836_0_0j2
  · exact n4836_0_0j3
  · exact n4836_0_0j4
  · exact n4836_0_0j5
  · exact n4836_0_0j6
  · exact n4836_0_0j7
  · exact n4836_0_0j8
  · exact n4836_0_0j9
  · exact n4836_0_0j10
private theorem n4837_0_0j0 : SpanFeatureComponent (atomOwner ⟨4837,by decide⟩) 127 (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) (⟨90547571,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4837_0_0v (by simp) n4837_0_0t0
private theorem n4837_0_0j1 : SpanFeatureComponent (atomOwner ⟨4837,by decide⟩) 127 (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) (⟨90547571,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4837_0_0v (by simp) n4837_0_0t1
private theorem n4837_0_0j2 : SpanFeatureComponent (atomOwner ⟨4837,by decide⟩) 127 (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) (⟨90547571,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4837_0_0v (by simp) n4837_0_0t2
private theorem n4837_0_0j3 : SpanFeatureComponent (atomOwner ⟨4837,by decide⟩) 127 (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) (⟨90547571,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4837_0_0v (by simp) n4837_0_0t3
private theorem n4837_0_0j5 : SpanFeatureComponent (atomOwner ⟨4837,by decide⟩) 127 (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) (⟨90547571,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4837_0_0v (by simp) n4837_0_0t5
private theorem n4837_0_0j6 : SpanFeatureComponent (atomOwner ⟨4837,by decide⟩) 127 (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) (⟨90547571,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4837_0_0v (fun _ => activeSpan127) n4837_0_0t6
private theorem n4837_0_0j7 : SpanFeatureComponent (atomOwner ⟨4837,by decide⟩) 127 (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) (⟨90547571,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4837_0_0v (by simp) n4837_0_0t7
private theorem n4837_0_0j8 : SpanFeatureComponent (atomOwner ⟨4837,by decide⟩) 127 (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) (⟨90547571,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4837_0_0v (by simp) n4837_0_0t8
private theorem n4837_0_0j9 : SpanFeatureComponent (atomOwner ⟨4837,by decide⟩) 127 (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) (⟨90547571,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4837_0_0v (by simp) n4837_0_0t9
private theorem n4837_0_0j4 : SpanFeatureComponent (atomOwner ⟨4837,by decide⟩) 127 (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) (⟨90547571,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4837_valid endpointValue4838_valid endpointPass4837_4
private theorem n4837_0_0j10 : SpanFeatureComponent (atomOwner ⟨4837,by decide⟩) 127 (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) (⟨90547571,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4837_valid endpointValue4838_valid endpointPass4837_10
theorem atomReplay4837 : Numerics.SpanFeatureBounds (atomOwner ⟨4837,by decide⟩) (atomSpan ⟨4837,by decide⟩) (atomLeft ⟨4837,by decide⟩) (atomRight ⟨4837,by decide⟩) := by
  have hs : atomSpan ⟨4837,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4837,by decide⟩ = (⟨28974982373,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4837,by decide⟩ = (⟨90547571,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4837_0_0j0
  · exact n4837_0_0j1
  · exact n4837_0_0j2
  · exact n4837_0_0j3
  · exact n4837_0_0j4
  · exact n4837_0_0j5
  · exact n4837_0_0j6
  · exact n4837_0_0j7
  · exact n4837_0_0j8
  · exact n4837_0_0j9
  · exact n4837_0_0j10
private theorem n4838_0_0j0 : SpanFeatureComponent (atomOwner ⟨4838,by decide⟩) 127 (⟨90547571,141557760,by decide,by decide⟩ : ℚ) (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4838_0_0v (by simp) n4838_0_0t0
private theorem n4838_0_0j1 : SpanFeatureComponent (atomOwner ⟨4838,by decide⟩) 127 (⟨90547571,141557760,by decide,by decide⟩ : ℚ) (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4838_0_0v (by simp) n4838_0_0t1
private theorem n4838_0_0j2 : SpanFeatureComponent (atomOwner ⟨4838,by decide⟩) 127 (⟨90547571,141557760,by decide,by decide⟩ : ℚ) (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4838_0_0v (by simp) n4838_0_0t2
private theorem n4838_0_0j3 : SpanFeatureComponent (atomOwner ⟨4838,by decide⟩) 127 (⟨90547571,141557760,by decide,by decide⟩ : ℚ) (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4838_0_0v (by simp) n4838_0_0t3
private theorem n4838_0_0j5 : SpanFeatureComponent (atomOwner ⟨4838,by decide⟩) 127 (⟨90547571,141557760,by decide,by decide⟩ : ℚ) (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4838_0_0v (by simp) n4838_0_0t5
private theorem n4838_0_0j6 : SpanFeatureComponent (atomOwner ⟨4838,by decide⟩) 127 (⟨90547571,141557760,by decide,by decide⟩ : ℚ) (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4838_0_0v (fun _ => activeSpan127) n4838_0_0t6
private theorem n4838_0_0j7 : SpanFeatureComponent (atomOwner ⟨4838,by decide⟩) 127 (⟨90547571,141557760,by decide,by decide⟩ : ℚ) (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4838_0_0v (by simp) n4838_0_0t7
private theorem n4838_0_0j8 : SpanFeatureComponent (atomOwner ⟨4838,by decide⟩) 127 (⟨90547571,141557760,by decide,by decide⟩ : ℚ) (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4838_0_0v (by simp) n4838_0_0t8
private theorem n4838_0_0j9 : SpanFeatureComponent (atomOwner ⟨4838,by decide⟩) 127 (⟨90547571,141557760,by decide,by decide⟩ : ℚ) (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4838_0_0v (by simp) n4838_0_0t9
private theorem n4838_0_0j4 : SpanFeatureComponent (atomOwner ⟨4838,by decide⟩) 127 (⟨90547571,141557760,by decide,by decide⟩ : ℚ) (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4838_valid endpointValue4839_valid endpointPass4838_4
private theorem n4838_0_0j10 : SpanFeatureComponent (atomOwner ⟨4838,by decide⟩) 127 (⟨90547571,141557760,by decide,by decide⟩ : ℚ) (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4838_valid endpointValue4839_valid endpointPass4838_10
theorem atomReplay4838 : Numerics.SpanFeatureBounds (atomOwner ⟨4838,by decide⟩) (atomSpan ⟨4838,by decide⟩) (atomLeft ⟨4838,by decide⟩) (atomRight ⟨4838,by decide⟩) := by
  have hs : atomSpan ⟨4838,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4838,by decide⟩ = (⟨90547571,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4838,by decide⟩ = (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4838_0_0j0
  · exact n4838_0_0j1
  · exact n4838_0_0j2
  · exact n4838_0_0j3
  · exact n4838_0_0j4
  · exact n4838_0_0j5
  · exact n4838_0_0j6
  · exact n4838_0_0j7
  · exact n4838_0_0j8
  · exact n4838_0_0j9
  · exact n4838_0_0j10
private theorem n4839_0_0j0 : SpanFeatureComponent (atomOwner ⟨4839,by decide⟩) 127 (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4839_0_0v (by simp) n4839_0_0t0
private theorem n4839_0_0j1 : SpanFeatureComponent (atomOwner ⟨4839,by decide⟩) 127 (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4839_0_0v (by simp) n4839_0_0t1
private theorem n4839_0_0j2 : SpanFeatureComponent (atomOwner ⟨4839,by decide⟩) 127 (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4839_0_0v (by simp) n4839_0_0t2
private theorem n4839_0_0j3 : SpanFeatureComponent (atomOwner ⟨4839,by decide⟩) 127 (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4839_0_0v (by simp) n4839_0_0t3
private theorem n4839_0_0j5 : SpanFeatureComponent (atomOwner ⟨4839,by decide⟩) 127 (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4839_0_0v (by simp) n4839_0_0t5
private theorem n4839_0_0j6 : SpanFeatureComponent (atomOwner ⟨4839,by decide⟩) 127 (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4839_0_0v (fun _ => activeSpan127) n4839_0_0t6
private theorem n4839_0_0j7 : SpanFeatureComponent (atomOwner ⟨4839,by decide⟩) 127 (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4839_0_0v (by simp) n4839_0_0t7
private theorem n4839_0_0j8 : SpanFeatureComponent (atomOwner ⟨4839,by decide⟩) 127 (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4839_0_0v (by simp) n4839_0_0t8
private theorem n4839_0_0j9 : SpanFeatureComponent (atomOwner ⟨4839,by decide⟩) 127 (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4839_0_0v (by simp) n4839_0_0t9
private theorem n4839_0_0j4 : SpanFeatureComponent (atomOwner ⟨4839,by decide⟩) 127 (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4839_valid endpointValue4840_valid endpointPass4839_4
private theorem n4839_0_0j10 : SpanFeatureComponent (atomOwner ⟨4839,by decide⟩) 127 (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4839_valid endpointValue4840_valid endpointPass4839_10
theorem atomReplay4839 : Numerics.SpanFeatureBounds (atomOwner ⟨4839,by decide⟩) (atomSpan ⟨4839,by decide⟩) (atomLeft ⟨4839,by decide⟩) (atomRight ⟨4839,by decide⟩) := by
  have hs : atomSpan ⟨4839,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4839,by decide⟩ = (⟨1073165241,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4839,by decide⟩ = (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4839_0_0j0
  · exact n4839_0_0j1
  · exact n4839_0_0j2
  · exact n4839_0_0j3
  · exact n4839_0_0j4
  · exact n4839_0_0j5
  · exact n4839_0_0j6
  · exact n4839_0_0j7
  · exact n4839_0_0j8
  · exact n4839_0_0j9
  · exact n4839_0_0j10
private theorem n4840_0_0j0 : SpanFeatureComponent (atomOwner ⟨4840,by decide⟩) 127 (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4840_0_0v (by simp) n4840_0_0t0
private theorem n4840_0_0j1 : SpanFeatureComponent (atomOwner ⟨4840,by decide⟩) 127 (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4840_0_0v (by simp) n4840_0_0t1
private theorem n4840_0_0j2 : SpanFeatureComponent (atomOwner ⟨4840,by decide⟩) 127 (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4840_0_0v (by simp) n4840_0_0t2
private theorem n4840_0_0j3 : SpanFeatureComponent (atomOwner ⟨4840,by decide⟩) 127 (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4840_0_0v (by simp) n4840_0_0t3
private theorem n4840_0_0j5 : SpanFeatureComponent (atomOwner ⟨4840,by decide⟩) 127 (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4840_0_0v (by simp) n4840_0_0t5
private theorem n4840_0_0j6 : SpanFeatureComponent (atomOwner ⟨4840,by decide⟩) 127 (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4840_0_0v (fun _ => activeSpan127) n4840_0_0t6
private theorem n4840_0_0j7 : SpanFeatureComponent (atomOwner ⟨4840,by decide⟩) 127 (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4840_0_0v (by simp) n4840_0_0t7
private theorem n4840_0_0j8 : SpanFeatureComponent (atomOwner ⟨4840,by decide⟩) 127 (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4840_0_0v (by simp) n4840_0_0t8
private theorem n4840_0_0j9 : SpanFeatureComponent (atomOwner ⟨4840,by decide⟩) 127 (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4840_0_0v (by simp) n4840_0_0t9
private theorem n4840_0_0j4 : SpanFeatureComponent (atomOwner ⟨4840,by decide⟩) 127 (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4840_valid endpointValue4841_valid endpointPass4840_4
private theorem n4840_0_0j10 : SpanFeatureComponent (atomOwner ⟨4840,by decide⟩) 127 (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4840_valid endpointValue4841_valid endpointPass4840_10
theorem atomReplay4840 : Numerics.SpanFeatureBounds (atomOwner ⟨4840,by decide⟩) (atomSpan ⟨4840,by decide⟩) (atomLeft ⟨4840,by decide⟩) (atomRight ⟨4840,by decide⟩) := by
  have hs : atomSpan ⟨4840,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4840,by decide⟩ = (⟨3621962341,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4840,by decide⟩ = (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4840_0_0j0
  · exact n4840_0_0j1
  · exact n4840_0_0j2
  · exact n4840_0_0j3
  · exact n4840_0_0j4
  · exact n4840_0_0j5
  · exact n4840_0_0j6
  · exact n4840_0_0j7
  · exact n4840_0_0j8
  · exact n4840_0_0j9
  · exact n4840_0_0j10
private theorem n4841_0_0j0 : SpanFeatureComponent (atomOwner ⟨4841,by decide⟩) 127 (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) (⟨2096077,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4841_0_0v (by simp) n4841_0_0t0
private theorem n4841_0_0j1 : SpanFeatureComponent (atomOwner ⟨4841,by decide⟩) 127 (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) (⟨2096077,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4841_0_0v (by simp) n4841_0_0t1
private theorem n4841_0_0j2 : SpanFeatureComponent (atomOwner ⟨4841,by decide⟩) 127 (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) (⟨2096077,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4841_0_0v (by simp) n4841_0_0t2
private theorem n4841_0_0j3 : SpanFeatureComponent (atomOwner ⟨4841,by decide⟩) 127 (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) (⟨2096077,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4841_0_0v (by simp) n4841_0_0t3
private theorem n4841_0_0j5 : SpanFeatureComponent (atomOwner ⟨4841,by decide⟩) 127 (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) (⟨2096077,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4841_0_0v (by simp) n4841_0_0t5
private theorem n4841_0_0j6 : SpanFeatureComponent (atomOwner ⟨4841,by decide⟩) 127 (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) (⟨2096077,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4841_0_0v (fun _ => activeSpan127) n4841_0_0t6
private theorem n4841_0_0j7 : SpanFeatureComponent (atomOwner ⟨4841,by decide⟩) 127 (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) (⟨2096077,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4841_0_0v (by simp) n4841_0_0t7
private theorem n4841_0_0j8 : SpanFeatureComponent (atomOwner ⟨4841,by decide⟩) 127 (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) (⟨2096077,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4841_0_0v (by simp) n4841_0_0t8
private theorem n4841_0_0j9 : SpanFeatureComponent (atomOwner ⟨4841,by decide⟩) 127 (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) (⟨2096077,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4841_0_0v (by simp) n4841_0_0t9
private theorem n4841_0_0j4 : SpanFeatureComponent (atomOwner ⟨4841,by decide⟩) 127 (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) (⟨2096077,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4841_valid endpointValue4842_valid endpointPass4841_4
private theorem n4841_0_0j10 : SpanFeatureComponent (atomOwner ⟨4841,by decide⟩) 127 (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) (⟨2096077,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4841_valid endpointValue4842_valid endpointPass4841_10
theorem atomReplay4841 : Numerics.SpanFeatureBounds (atomOwner ⟨4841,by decide⟩) (atomSpan ⟨4841,by decide⟩) (atomLeft ⟨4841,by decide⟩) (atomRight ⟨4841,by decide⟩) := by
  have hs : atomSpan ⟨4841,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4841,by decide⟩ = (⟨28975934377,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4841,by decide⟩ = (⟨2096077,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4841_0_0j0
  · exact n4841_0_0j1
  · exact n4841_0_0j2
  · exact n4841_0_0j3
  · exact n4841_0_0j4
  · exact n4841_0_0j5
  · exact n4841_0_0j6
  · exact n4841_0_0j7
  · exact n4841_0_0j8
  · exact n4841_0_0j9
  · exact n4841_0_0j10
private theorem n4842_0_0j0 : SpanFeatureComponent (atomOwner ⟨4842,by decide⟩) 127 (⟨2096077,3276800,by decide,by decide⟩ : ℚ) (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4842_0_0v (by simp) n4842_0_0t0
private theorem n4842_0_0j1 : SpanFeatureComponent (atomOwner ⟨4842,by decide⟩) 127 (⟨2096077,3276800,by decide,by decide⟩ : ℚ) (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4842_0_0v (by simp) n4842_0_0t1
private theorem n4842_0_0j2 : SpanFeatureComponent (atomOwner ⟨4842,by decide⟩) 127 (⟨2096077,3276800,by decide,by decide⟩ : ℚ) (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4842_0_0v (by simp) n4842_0_0t2
private theorem n4842_0_0j3 : SpanFeatureComponent (atomOwner ⟨4842,by decide⟩) 127 (⟨2096077,3276800,by decide,by decide⟩ : ℚ) (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4842_0_0v (by simp) n4842_0_0t3
private theorem n4842_0_0j5 : SpanFeatureComponent (atomOwner ⟨4842,by decide⟩) 127 (⟨2096077,3276800,by decide,by decide⟩ : ℚ) (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4842_0_0v (by simp) n4842_0_0t5
private theorem n4842_0_0j6 : SpanFeatureComponent (atomOwner ⟨4842,by decide⟩) 127 (⟨2096077,3276800,by decide,by decide⟩ : ℚ) (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4842_0_0v (fun _ => activeSpan127) n4842_0_0t6
private theorem n4842_0_0j7 : SpanFeatureComponent (atomOwner ⟨4842,by decide⟩) 127 (⟨2096077,3276800,by decide,by decide⟩ : ℚ) (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4842_0_0v (by simp) n4842_0_0t7
private theorem n4842_0_0j8 : SpanFeatureComponent (atomOwner ⟨4842,by decide⟩) 127 (⟨2096077,3276800,by decide,by decide⟩ : ℚ) (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4842_0_0v (by simp) n4842_0_0t8
private theorem n4842_0_0j9 : SpanFeatureComponent (atomOwner ⟨4842,by decide⟩) 127 (⟨2096077,3276800,by decide,by decide⟩ : ℚ) (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4842_0_0v (by simp) n4842_0_0t9
private theorem n4842_0_0j4 : SpanFeatureComponent (atomOwner ⟨4842,by decide⟩) 127 (⟨2096077,3276800,by decide,by decide⟩ : ℚ) (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4842_valid endpointValue4843_valid endpointPass4842_4
private theorem n4842_0_0j10 : SpanFeatureComponent (atomOwner ⟨4842,by decide⟩) 127 (⟨2096077,3276800,by decide,by decide⟩ : ℚ) (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4842_valid endpointValue4843_valid endpointPass4842_10
theorem atomReplay4842 : Numerics.SpanFeatureBounds (atomOwner ⟨4842,by decide⟩) (atomSpan ⟨4842,by decide⟩) (atomLeft ⟨4842,by decide⟩) (atomRight ⟨4842,by decide⟩) := by
  have hs : atomSpan ⟨4842,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4842,by decide⟩ = (⟨2096077,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4842,by decide⟩ = (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4842_0_0j0
  · exact n4842_0_0j1
  · exact n4842_0_0j2
  · exact n4842_0_0j3
  · exact n4842_0_0j4
  · exact n4842_0_0j5
  · exact n4842_0_0j6
  · exact n4842_0_0j7
  · exact n4842_0_0j8
  · exact n4842_0_0j9
  · exact n4842_0_0j10
private theorem n4843_0_0j0 : SpanFeatureComponent (atomOwner ⟨4843,by decide⟩) 127 (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4843_0_0v (by simp) n4843_0_0t0
private theorem n4843_0_0j1 : SpanFeatureComponent (atomOwner ⟨4843,by decide⟩) 127 (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4843_0_0v (by simp) n4843_0_0t1
private theorem n4843_0_0j2 : SpanFeatureComponent (atomOwner ⟨4843,by decide⟩) 127 (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4843_0_0v (by simp) n4843_0_0t2
private theorem n4843_0_0j3 : SpanFeatureComponent (atomOwner ⟨4843,by decide⟩) 127 (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4843_0_0v (by simp) n4843_0_0t3
private theorem n4843_0_0j5 : SpanFeatureComponent (atomOwner ⟨4843,by decide⟩) 127 (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4843_0_0v (by simp) n4843_0_0t5
private theorem n4843_0_0j6 : SpanFeatureComponent (atomOwner ⟨4843,by decide⟩) 127 (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4843_0_0v (fun _ => activeSpan127) n4843_0_0t6
private theorem n4843_0_0j7 : SpanFeatureComponent (atomOwner ⟨4843,by decide⟩) 127 (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4843_0_0v (by simp) n4843_0_0t7
private theorem n4843_0_0j8 : SpanFeatureComponent (atomOwner ⟨4843,by decide⟩) 127 (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4843_0_0v (by simp) n4843_0_0t8
private theorem n4843_0_0j9 : SpanFeatureComponent (atomOwner ⟨4843,by decide⟩) 127 (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4843_0_0v (by simp) n4843_0_0t9
private theorem n4843_0_0j4 : SpanFeatureComponent (atomOwner ⟨4843,by decide⟩) 127 (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4843_valid endpointValue4844_valid endpointPass4843_4
private theorem n4843_0_0j10 : SpanFeatureComponent (atomOwner ⟨4843,by decide⟩) 127 (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4843_valid endpointValue4844_valid endpointPass4843_10
theorem atomReplay4843 : Numerics.SpanFeatureBounds (atomOwner ⟨4843,by decide⟩) (atomSpan ⟨4843,by decide⟩) (atomLeft ⟨4843,by decide⟩) (atomRight ⟨4843,by decide⟩) := by
  have hs : atomSpan ⟨4843,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4843,by decide⟩ = (⟨5795280187,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4843,by decide⟩ = (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4843_0_0j0
  · exact n4843_0_0j1
  · exact n4843_0_0j2
  · exact n4843_0_0j3
  · exact n4843_0_0j4
  · exact n4843_0_0j5
  · exact n4843_0_0j6
  · exact n4843_0_0j7
  · exact n4843_0_0j8
  · exact n4843_0_0j9
  · exact n4843_0_0j10
private theorem n4844_0_0j0 : SpanFeatureComponent (atomOwner ⟨4844,by decide⟩) 127 (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4844_0_0v (by simp) n4844_0_0t0
private theorem n4844_0_0j1 : SpanFeatureComponent (atomOwner ⟨4844,by decide⟩) 127 (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4844_0_0v (by simp) n4844_0_0t1
private theorem n4844_0_0j2 : SpanFeatureComponent (atomOwner ⟨4844,by decide⟩) 127 (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4844_0_0v (by simp) n4844_0_0t2
private theorem n4844_0_0j3 : SpanFeatureComponent (atomOwner ⟨4844,by decide⟩) 127 (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4844_0_0v (by simp) n4844_0_0t3
private theorem n4844_0_0j5 : SpanFeatureComponent (atomOwner ⟨4844,by decide⟩) 127 (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4844_0_0v (by simp) n4844_0_0t5
private theorem n4844_0_0j6 : SpanFeatureComponent (atomOwner ⟨4844,by decide⟩) 127 (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4844_0_0v (fun _ => activeSpan127) n4844_0_0t6
private theorem n4844_0_0j7 : SpanFeatureComponent (atomOwner ⟨4844,by decide⟩) 127 (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4844_0_0v (by simp) n4844_0_0t7
private theorem n4844_0_0j8 : SpanFeatureComponent (atomOwner ⟨4844,by decide⟩) 127 (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4844_0_0v (by simp) n4844_0_0t8
private theorem n4844_0_0j9 : SpanFeatureComponent (atomOwner ⟨4844,by decide⟩) 127 (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4844_0_0v (by simp) n4844_0_0t9
private theorem n4844_0_0j4 : SpanFeatureComponent (atomOwner ⟨4844,by decide⟩) 127 (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4844_valid endpointValue4845_valid endpointPass4844_4
private theorem n4844_0_0j10 : SpanFeatureComponent (atomOwner ⟨4844,by decide⟩) 127 (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4844_valid endpointValue4845_valid endpointPass4844_10
theorem atomReplay4844 : Numerics.SpanFeatureBounds (atomOwner ⟨4844,by decide⟩) (atomSpan ⟨4844,by decide⟩) (atomLeft ⟨4844,by decide⟩) (atomRight ⟨4844,by decide⟩) := by
  have hs : atomSpan ⟨4844,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4844,by decide⟩ = (⟨3622078979,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4844,by decide⟩ = (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4844_0_0j0
  · exact n4844_0_0j1
  · exact n4844_0_0j2
  · exact n4844_0_0j3
  · exact n4844_0_0j4
  · exact n4844_0_0j5
  · exact n4844_0_0j6
  · exact n4844_0_0j7
  · exact n4844_0_0j8
  · exact n4844_0_0j9
  · exact n4844_0_0j10
private theorem n4845_0_0j0 : SpanFeatureComponent (atomOwner ⟨4845,by decide⟩) 127 (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) (⟨452767013,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4845_0_0v (by simp) n4845_0_0t0
private theorem n4845_0_0j1 : SpanFeatureComponent (atomOwner ⟨4845,by decide⟩) 127 (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) (⟨452767013,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4845_0_0v (by simp) n4845_0_0t1
private theorem n4845_0_0j2 : SpanFeatureComponent (atomOwner ⟨4845,by decide⟩) 127 (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) (⟨452767013,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4845_0_0v (by simp) n4845_0_0t2
private theorem n4845_0_0j3 : SpanFeatureComponent (atomOwner ⟨4845,by decide⟩) 127 (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) (⟨452767013,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4845_0_0v (by simp) n4845_0_0t3
private theorem n4845_0_0j5 : SpanFeatureComponent (atomOwner ⟨4845,by decide⟩) 127 (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) (⟨452767013,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4845_0_0v (by simp) n4845_0_0t5
private theorem n4845_0_0j6 : SpanFeatureComponent (atomOwner ⟨4845,by decide⟩) 127 (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) (⟨452767013,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4845_0_0v (fun _ => activeSpan127) n4845_0_0t6
private theorem n4845_0_0j7 : SpanFeatureComponent (atomOwner ⟨4845,by decide⟩) 127 (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) (⟨452767013,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4845_0_0v (by simp) n4845_0_0t7
private theorem n4845_0_0j8 : SpanFeatureComponent (atomOwner ⟨4845,by decide⟩) 127 (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) (⟨452767013,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4845_0_0v (by simp) n4845_0_0t8
private theorem n4845_0_0j9 : SpanFeatureComponent (atomOwner ⟨4845,by decide⟩) 127 (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) (⟨452767013,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4845_0_0v (by simp) n4845_0_0t9
private theorem n4845_0_0j4 : SpanFeatureComponent (atomOwner ⟨4845,by decide⟩) 127 (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) (⟨452767013,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4845_valid endpointValue4846_valid endpointPass4845_4
private theorem n4845_0_0j10 : SpanFeatureComponent (atomOwner ⟨4845,by decide⟩) 127 (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) (⟨452767013,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4845_valid endpointValue4846_valid endpointPass4845_10
theorem atomReplay4845 : Numerics.SpanFeatureBounds (atomOwner ⟨4845,by decide⟩) (atomSpan ⟨4845,by decide⟩) (atomLeft ⟨4845,by decide⟩) (atomRight ⟨4845,by decide⟩) := by
  have hs : atomSpan ⟨4845,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4845,by decide⟩ = (⟨1073217079,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4845,by decide⟩ = (⟨452767013,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4845_0_0j0
  · exact n4845_0_0j1
  · exact n4845_0_0j2
  · exact n4845_0_0j3
  · exact n4845_0_0j4
  · exact n4845_0_0j5
  · exact n4845_0_0j6
  · exact n4845_0_0j7
  · exact n4845_0_0j8
  · exact n4845_0_0j9
  · exact n4845_0_0j10
private theorem n4846_0_0j0 : SpanFeatureComponent (atomOwner ⟨4846,by decide⟩) 127 (⟨452767013,707788800,by decide,by decide⟩ : ℚ) (⟨5366211,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4846_0_0v (by simp) n4846_0_0t0
private theorem n4846_0_0j1 : SpanFeatureComponent (atomOwner ⟨4846,by decide⟩) 127 (⟨452767013,707788800,by decide,by decide⟩ : ℚ) (⟨5366211,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4846_0_0v (by simp) n4846_0_0t1
private theorem n4846_0_0j2 : SpanFeatureComponent (atomOwner ⟨4846,by decide⟩) 127 (⟨452767013,707788800,by decide,by decide⟩ : ℚ) (⟨5366211,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4846_0_0v (by simp) n4846_0_0t2
private theorem n4846_0_0j3 : SpanFeatureComponent (atomOwner ⟨4846,by decide⟩) 127 (⟨452767013,707788800,by decide,by decide⟩ : ℚ) (⟨5366211,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4846_0_0v (by simp) n4846_0_0t3
private theorem n4846_0_0j5 : SpanFeatureComponent (atomOwner ⟨4846,by decide⟩) 127 (⟨452767013,707788800,by decide,by decide⟩ : ℚ) (⟨5366211,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4846_0_0v (by simp) n4846_0_0t5
private theorem n4846_0_0j6 : SpanFeatureComponent (atomOwner ⟨4846,by decide⟩) 127 (⟨452767013,707788800,by decide,by decide⟩ : ℚ) (⟨5366211,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4846_0_0v (fun _ => activeSpan127) n4846_0_0t6
private theorem n4846_0_0j7 : SpanFeatureComponent (atomOwner ⟨4846,by decide⟩) 127 (⟨452767013,707788800,by decide,by decide⟩ : ℚ) (⟨5366211,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4846_0_0v (by simp) n4846_0_0t7
private theorem n4846_0_0j8 : SpanFeatureComponent (atomOwner ⟨4846,by decide⟩) 127 (⟨452767013,707788800,by decide,by decide⟩ : ℚ) (⟨5366211,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4846_0_0v (by simp) n4846_0_0t8
private theorem n4846_0_0j9 : SpanFeatureComponent (atomOwner ⟨4846,by decide⟩) 127 (⟨452767013,707788800,by decide,by decide⟩ : ℚ) (⟨5366211,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4846_0_0v (by simp) n4846_0_0t9
private theorem n4846_0_0j4 : SpanFeatureComponent (atomOwner ⟨4846,by decide⟩) 127 (⟨452767013,707788800,by decide,by decide⟩ : ℚ) (⟨5366211,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4846_valid endpointValue4847_valid endpointPass4846_4
private theorem n4846_0_0j10 : SpanFeatureComponent (atomOwner ⟨4846,by decide⟩) 127 (⟨452767013,707788800,by decide,by decide⟩ : ℚ) (⟨5366211,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4846_valid endpointValue4847_valid endpointPass4846_10
theorem atomReplay4846 : Numerics.SpanFeatureBounds (atomOwner ⟨4846,by decide⟩) (atomSpan ⟨4846,by decide⟩) (atomLeft ⟨4846,by decide⟩) (atomRight ⟨4846,by decide⟩) := by
  have hs : atomSpan ⟨4846,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4846,by decide⟩ = (⟨452767013,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4846,by decide⟩ = (⟨5366211,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4846_0_0j0
  · exact n4846_0_0j1
  · exact n4846_0_0j2
  · exact n4846_0_0j3
  · exact n4846_0_0j4
  · exact n4846_0_0j5
  · exact n4846_0_0j6
  · exact n4846_0_0j7
  · exact n4846_0_0j8
  · exact n4846_0_0j9
  · exact n4846_0_0j10
private theorem n4847_0_0j0 : SpanFeatureComponent (atomOwner ⟨4847,by decide⟩) 127 (⟨5366211,8388608,by decide,by decide⟩ : ℚ) (⟨7074703,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4847_0_0v (by simp) n4847_0_0t0
private theorem n4847_0_0j1 : SpanFeatureComponent (atomOwner ⟨4847,by decide⟩) 127 (⟨5366211,8388608,by decide,by decide⟩ : ℚ) (⟨7074703,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4847_0_0v (by simp) n4847_0_0t1
private theorem n4847_0_0j2 : SpanFeatureComponent (atomOwner ⟨4847,by decide⟩) 127 (⟨5366211,8388608,by decide,by decide⟩ : ℚ) (⟨7074703,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4847_0_0v (by simp) n4847_0_0t2
private theorem n4847_0_0j3 : SpanFeatureComponent (atomOwner ⟨4847,by decide⟩) 127 (⟨5366211,8388608,by decide,by decide⟩ : ℚ) (⟨7074703,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4847_0_0v (by simp) n4847_0_0t3
private theorem n4847_0_0j5 : SpanFeatureComponent (atomOwner ⟨4847,by decide⟩) 127 (⟨5366211,8388608,by decide,by decide⟩ : ℚ) (⟨7074703,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4847_0_0v (by simp) n4847_0_0t5
private theorem n4847_0_0j6 : SpanFeatureComponent (atomOwner ⟨4847,by decide⟩) 127 (⟨5366211,8388608,by decide,by decide⟩ : ℚ) (⟨7074703,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4847_0_0v (fun _ => activeSpan127) n4847_0_0t6
private theorem n4847_0_0j7 : SpanFeatureComponent (atomOwner ⟨4847,by decide⟩) 127 (⟨5366211,8388608,by decide,by decide⟩ : ℚ) (⟨7074703,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4847_0_0v (by simp) n4847_0_0t7
private theorem n4847_0_0j8 : SpanFeatureComponent (atomOwner ⟨4847,by decide⟩) 127 (⟨5366211,8388608,by decide,by decide⟩ : ℚ) (⟨7074703,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4847_0_0v (by simp) n4847_0_0t8
private theorem n4847_0_0j9 : SpanFeatureComponent (atomOwner ⟨4847,by decide⟩) 127 (⟨5366211,8388608,by decide,by decide⟩ : ℚ) (⟨7074703,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4847_0_0v (by simp) n4847_0_0t9
private theorem n4847_0_0j4 : SpanFeatureComponent (atomOwner ⟨4847,by decide⟩) 127 (⟨5366211,8388608,by decide,by decide⟩ : ℚ) (⟨7074703,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4847_valid endpointValue4848_valid endpointPass4847_4
private theorem n4847_0_0j10 : SpanFeatureComponent (atomOwner ⟨4847,by decide⟩) 127 (⟨5366211,8388608,by decide,by decide⟩ : ℚ) (⟨7074703,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4847_valid endpointValue4848_valid endpointPass4847_10
theorem atomReplay4847 : Numerics.SpanFeatureBounds (atomOwner ⟨4847,by decide⟩) (atomSpan ⟨4847,by decide⟩) (atomLeft ⟨4847,by decide⟩) (atomRight ⟨4847,by decide⟩) := by
  have hs : atomSpan ⟨4847,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4847,by decide⟩ = (⟨5366211,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4847,by decide⟩ = (⟨7074703,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4847_0_0j0
  · exact n4847_0_0j1
  · exact n4847_0_0j2
  · exact n4847_0_0j3
  · exact n4847_0_0j4
  · exact n4847_0_0j5
  · exact n4847_0_0j6
  · exact n4847_0_0j7
  · exact n4847_0_0j8
  · exact n4847_0_0j9
  · exact n4847_0_0j10
private theorem n4848_0_0j0 : SpanFeatureComponent (atomOwner ⟨4848,by decide⟩) 127 (⟨7074703,11059200,by decide,by decide⟩ : ℚ) (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4848_0_0v (by simp) n4848_0_0t0
private theorem n4848_0_0j1 : SpanFeatureComponent (atomOwner ⟨4848,by decide⟩) 127 (⟨7074703,11059200,by decide,by decide⟩ : ℚ) (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4848_0_0v (by simp) n4848_0_0t1
private theorem n4848_0_0j2 : SpanFeatureComponent (atomOwner ⟨4848,by decide⟩) 127 (⟨7074703,11059200,by decide,by decide⟩ : ℚ) (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4848_0_0v (by simp) n4848_0_0t2
private theorem n4848_0_0j3 : SpanFeatureComponent (atomOwner ⟨4848,by decide⟩) 127 (⟨7074703,11059200,by decide,by decide⟩ : ℚ) (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4848_0_0v (by simp) n4848_0_0t3
private theorem n4848_0_0j5 : SpanFeatureComponent (atomOwner ⟨4848,by decide⟩) 127 (⟨7074703,11059200,by decide,by decide⟩ : ℚ) (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4848_0_0v (by simp) n4848_0_0t5
private theorem n4848_0_0j6 : SpanFeatureComponent (atomOwner ⟨4848,by decide⟩) 127 (⟨7074703,11059200,by decide,by decide⟩ : ℚ) (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4848_0_0v (fun _ => activeSpan127) n4848_0_0t6
private theorem n4848_0_0j7 : SpanFeatureComponent (atomOwner ⟨4848,by decide⟩) 127 (⟨7074703,11059200,by decide,by decide⟩ : ℚ) (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4848_0_0v (by simp) n4848_0_0t7
private theorem n4848_0_0j8 : SpanFeatureComponent (atomOwner ⟨4848,by decide⟩) 127 (⟨7074703,11059200,by decide,by decide⟩ : ℚ) (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4848_0_0v (by simp) n4848_0_0t8
private theorem n4848_0_0j9 : SpanFeatureComponent (atomOwner ⟨4848,by decide⟩) 127 (⟨7074703,11059200,by decide,by decide⟩ : ℚ) (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4848_0_0v (by simp) n4848_0_0t9
private theorem n4848_0_0j4 : SpanFeatureComponent (atomOwner ⟨4848,by decide⟩) 127 (⟨7074703,11059200,by decide,by decide⟩ : ℚ) (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4848_valid endpointValue4849_valid endpointPass4848_4
private theorem n4848_0_0j10 : SpanFeatureComponent (atomOwner ⟨4848,by decide⟩) 127 (⟨7074703,11059200,by decide,by decide⟩ : ℚ) (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4848_valid endpointValue4849_valid endpointPass4848_10
theorem atomReplay4848 : Numerics.SpanFeatureBounds (atomOwner ⟨4848,by decide⟩) (atomSpan ⟨4848,by decide⟩) (atomLeft ⟨4848,by decide⟩) (atomRight ⟨4848,by decide⟩) := by
  have hs : atomSpan ⟨4848,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4848,by decide⟩ = (⟨7074703,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4848,by decide⟩ = (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4848_0_0j0
  · exact n4848_0_0j1
  · exact n4848_0_0j2
  · exact n4848_0_0j3
  · exact n4848_0_0j4
  · exact n4848_0_0j5
  · exact n4848_0_0j6
  · exact n4848_0_0j7
  · exact n4848_0_0j8
  · exact n4848_0_0j9
  · exact n4848_0_0j10
private theorem n4849_0_0j0 : SpanFeatureComponent (atomOwner ⟨4849,by decide⟩) 127 (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) (⟨16770169,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4849_0_0v (by simp) n4849_0_0t0
private theorem n4849_0_0j1 : SpanFeatureComponent (atomOwner ⟨4849,by decide⟩) 127 (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) (⟨16770169,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4849_0_0v (by simp) n4849_0_0t1
private theorem n4849_0_0j2 : SpanFeatureComponent (atomOwner ⟨4849,by decide⟩) 127 (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) (⟨16770169,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4849_0_0v (by simp) n4849_0_0t2
private theorem n4849_0_0j3 : SpanFeatureComponent (atomOwner ⟨4849,by decide⟩) 127 (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) (⟨16770169,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4849_0_0v (by simp) n4849_0_0t3
private theorem n4849_0_0j5 : SpanFeatureComponent (atomOwner ⟨4849,by decide⟩) 127 (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) (⟨16770169,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4849_0_0v (by simp) n4849_0_0t5
private theorem n4849_0_0j6 : SpanFeatureComponent (atomOwner ⟨4849,by decide⟩) 127 (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) (⟨16770169,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4849_0_0v (fun _ => activeSpan127) n4849_0_0t6
private theorem n4849_0_0j7 : SpanFeatureComponent (atomOwner ⟨4849,by decide⟩) 127 (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) (⟨16770169,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4849_0_0v (by simp) n4849_0_0t7
private theorem n4849_0_0j8 : SpanFeatureComponent (atomOwner ⟨4849,by decide⟩) 127 (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) (⟨16770169,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4849_0_0v (by simp) n4849_0_0t8
private theorem n4849_0_0j9 : SpanFeatureComponent (atomOwner ⟨4849,by decide⟩) 127 (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) (⟨16770169,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4849_0_0v (by simp) n4849_0_0t9
private theorem n4849_0_0j4 : SpanFeatureComponent (atomOwner ⟨4849,by decide⟩) 127 (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) (⟨16770169,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4849_valid endpointValue4850_valid endpointPass4849_4
private theorem n4849_0_0j10 : SpanFeatureComponent (atomOwner ⟨4849,by decide⟩) 127 (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) (⟨16770169,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4849_valid endpointValue4850_valid endpointPass4849_10
theorem atomReplay4849 : Numerics.SpanFeatureBounds (atomOwner ⟨4849,by decide⟩) (atomSpan ⟨4849,by decide⟩) (atomLeft ⟨4849,by decide⟩) (atomRight ⟨4849,by decide⟩) := by
  have hs : atomSpan ⟨4849,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4849,by decide⟩ = (⟨3622302631,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4849,by decide⟩ = (⟨16770169,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4849_0_0j0
  · exact n4849_0_0j1
  · exact n4849_0_0j2
  · exact n4849_0_0j3
  · exact n4849_0_0j4
  · exact n4849_0_0j5
  · exact n4849_0_0j6
  · exact n4849_0_0j7
  · exact n4849_0_0j8
  · exact n4849_0_0j9
  · exact n4849_0_0j10
private theorem n4850_0_0j0 : SpanFeatureComponent (atomOwner ⟨4850,by decide⟩) 127 (⟨16770169,26214400,by decide,by decide⟩ : ℚ) (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4850_0_0v (by simp) n4850_0_0t0
private theorem n4850_0_0j1 : SpanFeatureComponent (atomOwner ⟨4850,by decide⟩) 127 (⟨16770169,26214400,by decide,by decide⟩ : ℚ) (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4850_0_0v (by simp) n4850_0_0t1
private theorem n4850_0_0j2 : SpanFeatureComponent (atomOwner ⟨4850,by decide⟩) 127 (⟨16770169,26214400,by decide,by decide⟩ : ℚ) (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4850_0_0v (by simp) n4850_0_0t2
private theorem n4850_0_0j3 : SpanFeatureComponent (atomOwner ⟨4850,by decide⟩) 127 (⟨16770169,26214400,by decide,by decide⟩ : ℚ) (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4850_0_0v (by simp) n4850_0_0t3
private theorem n4850_0_0j5 : SpanFeatureComponent (atomOwner ⟨4850,by decide⟩) 127 (⟨16770169,26214400,by decide,by decide⟩ : ℚ) (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4850_0_0v (by simp) n4850_0_0t5
private theorem n4850_0_0j6 : SpanFeatureComponent (atomOwner ⟨4850,by decide⟩) 127 (⟨16770169,26214400,by decide,by decide⟩ : ℚ) (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4850_0_0v (fun _ => activeSpan127) n4850_0_0t6
private theorem n4850_0_0j7 : SpanFeatureComponent (atomOwner ⟨4850,by decide⟩) 127 (⟨16770169,26214400,by decide,by decide⟩ : ℚ) (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4850_0_0v (by simp) n4850_0_0t7
private theorem n4850_0_0j8 : SpanFeatureComponent (atomOwner ⟨4850,by decide⟩) 127 (⟨16770169,26214400,by decide,by decide⟩ : ℚ) (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4850_0_0v (by simp) n4850_0_0t8
private theorem n4850_0_0j9 : SpanFeatureComponent (atomOwner ⟨4850,by decide⟩) 127 (⟨16770169,26214400,by decide,by decide⟩ : ℚ) (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4850_0_0v (by simp) n4850_0_0t9
private theorem n4850_0_0j4 : SpanFeatureComponent (atomOwner ⟨4850,by decide⟩) 127 (⟨16770169,26214400,by decide,by decide⟩ : ℚ) (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4850_valid endpointValue4851_valid endpointPass4850_4
private theorem n4850_0_0j10 : SpanFeatureComponent (atomOwner ⟨4850,by decide⟩) 127 (⟨16770169,26214400,by decide,by decide⟩ : ℚ) (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4850_valid endpointValue4851_valid endpointPass4850_10
theorem atomReplay4850 : Numerics.SpanFeatureBounds (atomOwner ⟨4850,by decide⟩) (atomSpan ⟨4850,by decide⟩) (atomLeft ⟨4850,by decide⟩) (atomRight ⟨4850,by decide⟩) := by
  have hs : atomSpan ⟨4850,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4850,by decide⟩ = (⟨16770169,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4850,by decide⟩ = (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4850_0_0j0
  · exact n4850_0_0j1
  · exact n4850_0_0j2
  · exact n4850_0_0j3
  · exact n4850_0_0j4
  · exact n4850_0_0j5
  · exact n4850_0_0j6
  · exact n4850_0_0j7
  · exact n4850_0_0j8
  · exact n4850_0_0j9
  · exact n4850_0_0j10
private theorem n4851_0_0j0 : SpanFeatureComponent (atomOwner ⟨4851,by decide⟩) 127 (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) (⟨11320193,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4851_0_0v (by simp) n4851_0_0t0
private theorem n4851_0_0j1 : SpanFeatureComponent (atomOwner ⟨4851,by decide⟩) 127 (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) (⟨11320193,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4851_0_0v (by simp) n4851_0_0t1
private theorem n4851_0_0j2 : SpanFeatureComponent (atomOwner ⟨4851,by decide⟩) 127 (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) (⟨11320193,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4851_0_0v (by simp) n4851_0_0t2
private theorem n4851_0_0j3 : SpanFeatureComponent (atomOwner ⟨4851,by decide⟩) 127 (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) (⟨11320193,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4851_0_0v (by simp) n4851_0_0t3
private theorem n4851_0_0j5 : SpanFeatureComponent (atomOwner ⟨4851,by decide⟩) 127 (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) (⟨11320193,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4851_0_0v (by simp) n4851_0_0t5
private theorem n4851_0_0j6 : SpanFeatureComponent (atomOwner ⟨4851,by decide⟩) 127 (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) (⟨11320193,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4851_0_0v (fun _ => activeSpan127) n4851_0_0t6
private theorem n4851_0_0j7 : SpanFeatureComponent (atomOwner ⟨4851,by decide⟩) 127 (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) (⟨11320193,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4851_0_0v (by simp) n4851_0_0t7
private theorem n4851_0_0j8 : SpanFeatureComponent (atomOwner ⟨4851,by decide⟩) 127 (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) (⟨11320193,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4851_0_0v (by simp) n4851_0_0t8
private theorem n4851_0_0j9 : SpanFeatureComponent (atomOwner ⟨4851,by decide⟩) 127 (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) (⟨11320193,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4851_0_0v (by simp) n4851_0_0t9
private theorem n4851_0_0j4 : SpanFeatureComponent (atomOwner ⟨4851,by decide⟩) 127 (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) (⟨11320193,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4851_valid endpointValue4852_valid endpointPass4851_4
private theorem n4851_0_0j10 : SpanFeatureComponent (atomOwner ⟨4851,by decide⟩) 127 (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) (⟨11320193,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4851_valid endpointValue4852_valid endpointPass4851_10
theorem atomReplay4851 : Numerics.SpanFeatureBounds (atomOwner ⟨4851,by decide⟩) (atomSpan ⟨4851,by decide⟩) (atomLeft ⟨4851,by decide⟩) (atomRight ⟨4851,by decide⟩) := by
  have hs : atomSpan ⟨4851,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4851,by decide⟩ = (⟨3622409549,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4851,by decide⟩ = (⟨11320193,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4851_0_0j0
  · exact n4851_0_0j1
  · exact n4851_0_0j2
  · exact n4851_0_0j3
  · exact n4851_0_0j4
  · exact n4851_0_0j5
  · exact n4851_0_0j6
  · exact n4851_0_0j7
  · exact n4851_0_0j8
  · exact n4851_0_0j9
  · exact n4851_0_0j10
private theorem n4852_0_0j0 : SpanFeatureComponent (atomOwner ⟨4852,by decide⟩) 127 (⟨11320193,17694720,by decide,by decide⟩ : ℚ) (⟨134167153,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4852_0_0v (by simp) n4852_0_0t0
private theorem n4852_0_0j1 : SpanFeatureComponent (atomOwner ⟨4852,by decide⟩) 127 (⟨11320193,17694720,by decide,by decide⟩ : ℚ) (⟨134167153,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4852_0_0v (by simp) n4852_0_0t1
private theorem n4852_0_0j2 : SpanFeatureComponent (atomOwner ⟨4852,by decide⟩) 127 (⟨11320193,17694720,by decide,by decide⟩ : ℚ) (⟨134167153,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4852_0_0v (by simp) n4852_0_0t2
private theorem n4852_0_0j3 : SpanFeatureComponent (atomOwner ⟨4852,by decide⟩) 127 (⟨11320193,17694720,by decide,by decide⟩ : ℚ) (⟨134167153,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4852_0_0v (by simp) n4852_0_0t3
private theorem n4852_0_0j5 : SpanFeatureComponent (atomOwner ⟨4852,by decide⟩) 127 (⟨11320193,17694720,by decide,by decide⟩ : ℚ) (⟨134167153,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4852_0_0v (by simp) n4852_0_0t5
private theorem n4852_0_0j6 : SpanFeatureComponent (atomOwner ⟨4852,by decide⟩) 127 (⟨11320193,17694720,by decide,by decide⟩ : ℚ) (⟨134167153,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4852_0_0v (fun _ => activeSpan127) n4852_0_0t6
private theorem n4852_0_0j7 : SpanFeatureComponent (atomOwner ⟨4852,by decide⟩) 127 (⟨11320193,17694720,by decide,by decide⟩ : ℚ) (⟨134167153,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4852_0_0v (by simp) n4852_0_0t7
private theorem n4852_0_0j8 : SpanFeatureComponent (atomOwner ⟨4852,by decide⟩) 127 (⟨11320193,17694720,by decide,by decide⟩ : ℚ) (⟨134167153,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4852_0_0v (by simp) n4852_0_0t8
private theorem n4852_0_0j9 : SpanFeatureComponent (atomOwner ⟨4852,by decide⟩) 127 (⟨11320193,17694720,by decide,by decide⟩ : ℚ) (⟨134167153,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4852_0_0v (by simp) n4852_0_0t9
private theorem n4852_0_0j4 : SpanFeatureComponent (atomOwner ⟨4852,by decide⟩) 127 (⟨11320193,17694720,by decide,by decide⟩ : ℚ) (⟨134167153,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4852_valid endpointValue4853_valid endpointPass4852_4
private theorem n4852_0_0j10 : SpanFeatureComponent (atomOwner ⟨4852,by decide⟩) 127 (⟨11320193,17694720,by decide,by decide⟩ : ℚ) (⟨134167153,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4852_valid endpointValue4853_valid endpointPass4852_10
theorem atomReplay4852 : Numerics.SpanFeatureBounds (atomOwner ⟨4852,by decide⟩) (atomSpan ⟨4852,by decide⟩) (atomLeft ⟨4852,by decide⟩) (atomRight ⟨4852,by decide⟩) := by
  have hs : atomSpan ⟨4852,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4852,by decide⟩ = (⟨11320193,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4852,by decide⟩ = (⟨134167153,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4852_0_0j0
  · exact n4852_0_0j1
  · exact n4852_0_0j2
  · exact n4852_0_0j3
  · exact n4852_0_0j4
  · exact n4852_0_0j5
  · exact n4852_0_0j6
  · exact n4852_0_0j7
  · exact n4852_0_0j8
  · exact n4852_0_0j9
  · exact n4852_0_0j10
private theorem n4853_0_0j0 : SpanFeatureComponent (atomOwner ⟨4853,by decide⟩) 127 (⟨134167153,209715200,by decide,by decide⟩ : ℚ) (⟨452820457,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4853_0_0v (by simp) n4853_0_0t0
private theorem n4853_0_0j1 : SpanFeatureComponent (atomOwner ⟨4853,by decide⟩) 127 (⟨134167153,209715200,by decide,by decide⟩ : ℚ) (⟨452820457,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4853_0_0v (by simp) n4853_0_0t1
private theorem n4853_0_0j2 : SpanFeatureComponent (atomOwner ⟨4853,by decide⟩) 127 (⟨134167153,209715200,by decide,by decide⟩ : ℚ) (⟨452820457,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4853_0_0v (by simp) n4853_0_0t2
private theorem n4853_0_0j3 : SpanFeatureComponent (atomOwner ⟨4853,by decide⟩) 127 (⟨134167153,209715200,by decide,by decide⟩ : ℚ) (⟨452820457,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4853_0_0v (by simp) n4853_0_0t3
private theorem n4853_0_0j5 : SpanFeatureComponent (atomOwner ⟨4853,by decide⟩) 127 (⟨134167153,209715200,by decide,by decide⟩ : ℚ) (⟨452820457,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4853_0_0v (by simp) n4853_0_0t5
private theorem n4853_0_0j6 : SpanFeatureComponent (atomOwner ⟨4853,by decide⟩) 127 (⟨134167153,209715200,by decide,by decide⟩ : ℚ) (⟨452820457,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4853_0_0v (fun _ => activeSpan127) n4853_0_0t6
private theorem n4853_0_0j7 : SpanFeatureComponent (atomOwner ⟨4853,by decide⟩) 127 (⟨134167153,209715200,by decide,by decide⟩ : ℚ) (⟨452820457,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4853_0_0v (by simp) n4853_0_0t7
private theorem n4853_0_0j8 : SpanFeatureComponent (atomOwner ⟨4853,by decide⟩) 127 (⟨134167153,209715200,by decide,by decide⟩ : ℚ) (⟨452820457,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4853_0_0v (by simp) n4853_0_0t8
private theorem n4853_0_0j9 : SpanFeatureComponent (atomOwner ⟨4853,by decide⟩) 127 (⟨134167153,209715200,by decide,by decide⟩ : ℚ) (⟨452820457,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4853_0_0v (by simp) n4853_0_0t9
private theorem n4853_0_0j4 : SpanFeatureComponent (atomOwner ⟨4853,by decide⟩) 127 (⟨134167153,209715200,by decide,by decide⟩ : ℚ) (⟨452820457,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4853_valid endpointValue4854_valid endpointPass4853_4
private theorem n4853_0_0j10 : SpanFeatureComponent (atomOwner ⟨4853,by decide⟩) 127 (⟨134167153,209715200,by decide,by decide⟩ : ℚ) (⟨452820457,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4853_valid endpointValue4854_valid endpointPass4853_10
theorem atomReplay4853 : Numerics.SpanFeatureBounds (atomOwner ⟨4853,by decide⟩) (atomSpan ⟨4853,by decide⟩) (atomLeft ⟨4853,by decide⟩) (atomRight ⟨4853,by decide⟩) := by
  have hs : atomSpan ⟨4853,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4853,by decide⟩ = (⟨134167153,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4853,by decide⟩ = (⟨452820457,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4853_0_0j0
  · exact n4853_0_0j1
  · exact n4853_0_0j2
  · exact n4853_0_0j3
  · exact n4853_0_0j4
  · exact n4853_0_0j5
  · exact n4853_0_0j6
  · exact n4853_0_0j7
  · exact n4853_0_0j8
  · exact n4853_0_0j9
  · exact n4853_0_0j10
private theorem n4854_0_0j0 : SpanFeatureComponent (atomOwner ⟨4854,by decide⟩) 127 (⟨452820457,707788800,by decide,by decide⟩ : ℚ) (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4854_0_0v (by simp) n4854_0_0t0
private theorem n4854_0_0j1 : SpanFeatureComponent (atomOwner ⟨4854,by decide⟩) 127 (⟨452820457,707788800,by decide,by decide⟩ : ℚ) (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4854_0_0v (by simp) n4854_0_0t1
private theorem n4854_0_0j2 : SpanFeatureComponent (atomOwner ⟨4854,by decide⟩) 127 (⟨452820457,707788800,by decide,by decide⟩ : ℚ) (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4854_0_0v (by simp) n4854_0_0t2
private theorem n4854_0_0j3 : SpanFeatureComponent (atomOwner ⟨4854,by decide⟩) 127 (⟨452820457,707788800,by decide,by decide⟩ : ℚ) (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4854_0_0v (by simp) n4854_0_0t3
private theorem n4854_0_0j5 : SpanFeatureComponent (atomOwner ⟨4854,by decide⟩) 127 (⟨452820457,707788800,by decide,by decide⟩ : ℚ) (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4854_0_0v (by simp) n4854_0_0t5
private theorem n4854_0_0j6 : SpanFeatureComponent (atomOwner ⟨4854,by decide⟩) 127 (⟨452820457,707788800,by decide,by decide⟩ : ℚ) (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4854_0_0v (fun _ => activeSpan127) n4854_0_0t6
private theorem n4854_0_0j7 : SpanFeatureComponent (atomOwner ⟨4854,by decide⟩) 127 (⟨452820457,707788800,by decide,by decide⟩ : ℚ) (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4854_0_0v (by simp) n4854_0_0t7
private theorem n4854_0_0j8 : SpanFeatureComponent (atomOwner ⟨4854,by decide⟩) 127 (⟨452820457,707788800,by decide,by decide⟩ : ℚ) (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4854_0_0v (by simp) n4854_0_0t8
private theorem n4854_0_0j9 : SpanFeatureComponent (atomOwner ⟨4854,by decide⟩) 127 (⟨452820457,707788800,by decide,by decide⟩ : ℚ) (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4854_0_0v (by simp) n4854_0_0t9
private theorem n4854_0_0j4 : SpanFeatureComponent (atomOwner ⟨4854,by decide⟩) 127 (⟨452820457,707788800,by decide,by decide⟩ : ℚ) (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4854_valid endpointValue4855_valid endpointPass4854_4
private theorem n4854_0_0j10 : SpanFeatureComponent (atomOwner ⟨4854,by decide⟩) 127 (⟨452820457,707788800,by decide,by decide⟩ : ℚ) (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4854_valid endpointValue4855_valid endpointPass4854_10
theorem atomReplay4854 : Numerics.SpanFeatureBounds (atomOwner ⟨4854,by decide⟩) (atomSpan ⟨4854,by decide⟩) (atomLeft ⟨4854,by decide⟩) (atomRight ⟨4854,by decide⟩) := by
  have hs : atomSpan ⟨4854,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4854,by decide⟩ = (⟨452820457,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4854,by decide⟩ = (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4854_0_0j0
  · exact n4854_0_0j1
  · exact n4854_0_0j2
  · exact n4854_0_0j3
  · exact n4854_0_0j4
  · exact n4854_0_0j5
  · exact n4854_0_0j6
  · exact n4854_0_0j7
  · exact n4854_0_0j8
  · exact n4854_0_0j9
  · exact n4854_0_0j10
private theorem n4855_0_0j0 : SpanFeatureComponent (atomOwner ⟨4855,by decide⟩) 127 (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) (⟨32757,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4855_0_0v (by simp) n4855_0_0t0
private theorem n4855_0_0j1 : SpanFeatureComponent (atomOwner ⟨4855,by decide⟩) 127 (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) (⟨32757,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4855_0_0v (by simp) n4855_0_0t1
private theorem n4855_0_0j2 : SpanFeatureComponent (atomOwner ⟨4855,by decide⟩) 127 (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) (⟨32757,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4855_0_0v (by simp) n4855_0_0t2
private theorem n4855_0_0j3 : SpanFeatureComponent (atomOwner ⟨4855,by decide⟩) 127 (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) (⟨32757,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4855_0_0v (by simp) n4855_0_0t3
private theorem n4855_0_0j5 : SpanFeatureComponent (atomOwner ⟨4855,by decide⟩) 127 (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) (⟨32757,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4855_0_0v (by simp) n4855_0_0t5
private theorem n4855_0_0j6 : SpanFeatureComponent (atomOwner ⟨4855,by decide⟩) 127 (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) (⟨32757,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4855_0_0v (fun _ => activeSpan127) n4855_0_0t6
private theorem n4855_0_0j7 : SpanFeatureComponent (atomOwner ⟨4855,by decide⟩) 127 (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) (⟨32757,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4855_0_0v (by simp) n4855_0_0t7
private theorem n4855_0_0j8 : SpanFeatureComponent (atomOwner ⟨4855,by decide⟩) 127 (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) (⟨32757,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4855_0_0v (by simp) n4855_0_0t8
private theorem n4855_0_0j9 : SpanFeatureComponent (atomOwner ⟨4855,by decide⟩) 127 (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) (⟨32757,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4855_0_0v (by simp) n4855_0_0t9
private theorem n4855_0_0j4 : SpanFeatureComponent (atomOwner ⟨4855,by decide⟩) 127 (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) (⟨32757,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4855_valid endpointValue4856_valid endpointPass4855_4
private theorem n4855_0_0j10 : SpanFeatureComponent (atomOwner ⟨4855,by decide⟩) 127 (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) (⟨32757,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4855_valid endpointValue4856_valid endpointPass4855_10
theorem atomReplay4855 : Numerics.SpanFeatureBounds (atomOwner ⟨4855,by decide⟩) (atomSpan ⟨4855,by decide⟩) (atomLeft ⟨4855,by decide⟩) (atomRight ⟨4855,by decide⟩) := by
  have hs : atomSpan ⟨4855,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4855,by decide⟩ = (⟨3622613329,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4855,by decide⟩ = (⟨32757,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4855_0_0j0
  · exact n4855_0_0j1
  · exact n4855_0_0j2
  · exact n4855_0_0j3
  · exact n4855_0_0j4
  · exact n4855_0_0j5
  · exact n4855_0_0j6
  · exact n4855_0_0j7
  · exact n4855_0_0j8
  · exact n4855_0_0j9
  · exact n4855_0_0j10
private theorem n4856_0_0j0 : SpanFeatureComponent (atomOwner ⟨4856,by decide⟩) 127 (⟨32757,51200,by decide,by decide⟩ : ℚ) (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4856_0_0v (by simp) n4856_0_0t0
private theorem n4856_0_0j1 : SpanFeatureComponent (atomOwner ⟨4856,by decide⟩) 127 (⟨32757,51200,by decide,by decide⟩ : ℚ) (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4856_0_0v (by simp) n4856_0_0t1
private theorem n4856_0_0j2 : SpanFeatureComponent (atomOwner ⟨4856,by decide⟩) 127 (⟨32757,51200,by decide,by decide⟩ : ℚ) (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4856_0_0v (by simp) n4856_0_0t2
private theorem n4856_0_0j3 : SpanFeatureComponent (atomOwner ⟨4856,by decide⟩) 127 (⟨32757,51200,by decide,by decide⟩ : ℚ) (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4856_0_0v (by simp) n4856_0_0t3
private theorem n4856_0_0j5 : SpanFeatureComponent (atomOwner ⟨4856,by decide⟩) 127 (⟨32757,51200,by decide,by decide⟩ : ℚ) (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4856_0_0v (by simp) n4856_0_0t5
private theorem n4856_0_0j6 : SpanFeatureComponent (atomOwner ⟨4856,by decide⟩) 127 (⟨32757,51200,by decide,by decide⟩ : ℚ) (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4856_0_0v (fun _ => activeSpan127) n4856_0_0t6
private theorem n4856_0_0j7 : SpanFeatureComponent (atomOwner ⟨4856,by decide⟩) 127 (⟨32757,51200,by decide,by decide⟩ : ℚ) (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4856_0_0v (by simp) n4856_0_0t7
private theorem n4856_0_0j8 : SpanFeatureComponent (atomOwner ⟨4856,by decide⟩) 127 (⟨32757,51200,by decide,by decide⟩ : ℚ) (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4856_0_0v (by simp) n4856_0_0t8
private theorem n4856_0_0j9 : SpanFeatureComponent (atomOwner ⟨4856,by decide⟩) 127 (⟨32757,51200,by decide,by decide⟩ : ℚ) (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4856_0_0v (by simp) n4856_0_0t9
private theorem n4856_0_0j4 : SpanFeatureComponent (atomOwner ⟨4856,by decide⟩) 127 (⟨32757,51200,by decide,by decide⟩ : ℚ) (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4856_valid endpointValue4857_valid endpointPass4856_4
private theorem n4856_0_0j10 : SpanFeatureComponent (atomOwner ⟨4856,by decide⟩) 127 (⟨32757,51200,by decide,by decide⟩ : ℚ) (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4856_valid endpointValue4857_valid endpointPass4856_10
theorem atomReplay4856 : Numerics.SpanFeatureBounds (atomOwner ⟨4856,by decide⟩) (atomSpan ⟨4856,by decide⟩) (atomLeft ⟨4856,by decide⟩) (atomRight ⟨4856,by decide⟩) := by
  have hs : atomSpan ⟨4856,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4856,by decide⟩ = (⟨32757,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4856,by decide⟩ = (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4856_0_0j0
  · exact n4856_0_0j1
  · exact n4856_0_0j2
  · exact n4856_0_0j3
  · exact n4856_0_0j4
  · exact n4856_0_0j5
  · exact n4856_0_0j6
  · exact n4856_0_0j7
  · exact n4856_0_0j8
  · exact n4856_0_0j9
  · exact n4856_0_0j10
private theorem n4857_0_0j0 : SpanFeatureComponent (atomOwner ⟨4857,by decide⟩) 127 (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) (⟨452844647,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4857_0_0v (by simp) n4857_0_0t0
private theorem n4857_0_0j1 : SpanFeatureComponent (atomOwner ⟨4857,by decide⟩) 127 (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) (⟨452844647,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4857_0_0v (by simp) n4857_0_0t1
private theorem n4857_0_0j2 : SpanFeatureComponent (atomOwner ⟨4857,by decide⟩) 127 (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) (⟨452844647,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4857_0_0v (by simp) n4857_0_0t2
private theorem n4857_0_0j3 : SpanFeatureComponent (atomOwner ⟨4857,by decide⟩) 127 (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) (⟨452844647,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4857_0_0v (by simp) n4857_0_0t3
private theorem n4857_0_0j5 : SpanFeatureComponent (atomOwner ⟨4857,by decide⟩) 127 (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) (⟨452844647,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4857_0_0v (by simp) n4857_0_0t5
private theorem n4857_0_0j6 : SpanFeatureComponent (atomOwner ⟨4857,by decide⟩) 127 (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) (⟨452844647,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4857_0_0v (fun _ => activeSpan127) n4857_0_0t6
private theorem n4857_0_0j7 : SpanFeatureComponent (atomOwner ⟨4857,by decide⟩) 127 (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) (⟨452844647,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4857_0_0v (by simp) n4857_0_0t7
private theorem n4857_0_0j8 : SpanFeatureComponent (atomOwner ⟨4857,by decide⟩) 127 (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) (⟨452844647,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4857_0_0v (by simp) n4857_0_0t8
private theorem n4857_0_0j9 : SpanFeatureComponent (atomOwner ⟨4857,by decide⟩) 127 (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) (⟨452844647,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4857_0_0v (by simp) n4857_0_0t9
private theorem n4857_0_0j4 : SpanFeatureComponent (atomOwner ⟨4857,by decide⟩) 127 (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) (⟨452844647,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4857_valid endpointValue4858_valid endpointPass4857_4
private theorem n4857_0_0j10 : SpanFeatureComponent (atomOwner ⟨4857,by decide⟩) 127 (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) (⟨452844647,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4857_valid endpointValue4858_valid endpointPass4857_10
theorem atomReplay4857 : Numerics.SpanFeatureBounds (atomOwner ⟨4857,by decide⟩) (atomSpan ⟨4857,by decide⟩) (atomLeft ⟨4857,by decide⟩) (atomRight ⟨4857,by decide⟩) := by
  have hs : atomSpan ⟨4857,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4857,by decide⟩ = (⟨724542019,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4857,by decide⟩ = (⟨452844647,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4857_0_0j0
  · exact n4857_0_0j1
  · exact n4857_0_0j2
  · exact n4857_0_0j3
  · exact n4857_0_0j4
  · exact n4857_0_0j5
  · exact n4857_0_0j6
  · exact n4857_0_0j7
  · exact n4857_0_0j8
  · exact n4857_0_0j9
  · exact n4857_0_0j10
private theorem n4858_0_0j0 : SpanFeatureComponent (atomOwner ⟨4858,by decide⟩) 127 (⟨452844647,707788800,by decide,by decide⟩ : ℚ) (⟨134177903,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4858_0_0v (by simp) n4858_0_0t0
private theorem n4858_0_0j1 : SpanFeatureComponent (atomOwner ⟨4858,by decide⟩) 127 (⟨452844647,707788800,by decide,by decide⟩ : ℚ) (⟨134177903,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4858_0_0v (by simp) n4858_0_0t1
private theorem n4858_0_0j2 : SpanFeatureComponent (atomOwner ⟨4858,by decide⟩) 127 (⟨452844647,707788800,by decide,by decide⟩ : ℚ) (⟨134177903,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4858_0_0v (by simp) n4858_0_0t2
private theorem n4858_0_0j3 : SpanFeatureComponent (atomOwner ⟨4858,by decide⟩) 127 (⟨452844647,707788800,by decide,by decide⟩ : ℚ) (⟨134177903,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4858_0_0v (by simp) n4858_0_0t3
private theorem n4858_0_0j5 : SpanFeatureComponent (atomOwner ⟨4858,by decide⟩) 127 (⟨452844647,707788800,by decide,by decide⟩ : ℚ) (⟨134177903,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4858_0_0v (by simp) n4858_0_0t5
private theorem n4858_0_0j6 : SpanFeatureComponent (atomOwner ⟨4858,by decide⟩) 127 (⟨452844647,707788800,by decide,by decide⟩ : ℚ) (⟨134177903,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4858_0_0v (fun _ => activeSpan127) n4858_0_0t6
private theorem n4858_0_0j7 : SpanFeatureComponent (atomOwner ⟨4858,by decide⟩) 127 (⟨452844647,707788800,by decide,by decide⟩ : ℚ) (⟨134177903,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4858_0_0v (by simp) n4858_0_0t7
private theorem n4858_0_0j8 : SpanFeatureComponent (atomOwner ⟨4858,by decide⟩) 127 (⟨452844647,707788800,by decide,by decide⟩ : ℚ) (⟨134177903,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4858_0_0v (by simp) n4858_0_0t8
private theorem n4858_0_0j9 : SpanFeatureComponent (atomOwner ⟨4858,by decide⟩) 127 (⟨452844647,707788800,by decide,by decide⟩ : ℚ) (⟨134177903,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4858_0_0v (by simp) n4858_0_0t9
private theorem n4858_0_0j4 : SpanFeatureComponent (atomOwner ⟨4858,by decide⟩) 127 (⟨452844647,707788800,by decide,by decide⟩ : ℚ) (⟨134177903,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4858_valid endpointValue4859_valid endpointPass4858_4
private theorem n4858_0_0j10 : SpanFeatureComponent (atomOwner ⟨4858,by decide⟩) 127 (⟨452844647,707788800,by decide,by decide⟩ : ℚ) (⟨134177903,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4858_valid endpointValue4859_valid endpointPass4858_10
theorem atomReplay4858 : Numerics.SpanFeatureBounds (atomOwner ⟨4858,by decide⟩) (atomSpan ⟨4858,by decide⟩) (atomLeft ⟨4858,by decide⟩) (atomRight ⟨4858,by decide⟩) := by
  have hs : atomSpan ⟨4858,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4858,by decide⟩ = (⟨452844647,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4858,by decide⟩ = (⟨134177903,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4858_0_0j0
  · exact n4858_0_0j1
  · exact n4858_0_0j2
  · exact n4858_0_0j3
  · exact n4858_0_0j4
  · exact n4858_0_0j5
  · exact n4858_0_0j6
  · exact n4858_0_0j7
  · exact n4858_0_0j8
  · exact n4858_0_0j9
  · exact n4858_0_0j10
private theorem n4859_0_0j0 : SpanFeatureComponent (atomOwner ⟨4859,by decide⟩) 127 (⟨134177903,209715200,by decide,by decide⟩ : ℚ) (⟨56607011,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4859_0_0v (by simp) n4859_0_0t0
private theorem n4859_0_0j1 : SpanFeatureComponent (atomOwner ⟨4859,by decide⟩) 127 (⟨134177903,209715200,by decide,by decide⟩ : ℚ) (⟨56607011,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4859_0_0v (by simp) n4859_0_0t1
private theorem n4859_0_0j2 : SpanFeatureComponent (atomOwner ⟨4859,by decide⟩) 127 (⟨134177903,209715200,by decide,by decide⟩ : ℚ) (⟨56607011,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4859_0_0v (by simp) n4859_0_0t2
private theorem n4859_0_0j3 : SpanFeatureComponent (atomOwner ⟨4859,by decide⟩) 127 (⟨134177903,209715200,by decide,by decide⟩ : ℚ) (⟨56607011,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4859_0_0v (by simp) n4859_0_0t3
private theorem n4859_0_0j5 : SpanFeatureComponent (atomOwner ⟨4859,by decide⟩) 127 (⟨134177903,209715200,by decide,by decide⟩ : ℚ) (⟨56607011,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4859_0_0v (by simp) n4859_0_0t5
private theorem n4859_0_0j6 : SpanFeatureComponent (atomOwner ⟨4859,by decide⟩) 127 (⟨134177903,209715200,by decide,by decide⟩ : ℚ) (⟨56607011,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4859_0_0v (fun _ => activeSpan127) n4859_0_0t6
private theorem n4859_0_0j7 : SpanFeatureComponent (atomOwner ⟨4859,by decide⟩) 127 (⟨134177903,209715200,by decide,by decide⟩ : ℚ) (⟨56607011,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4859_0_0v (by simp) n4859_0_0t7
private theorem n4859_0_0j8 : SpanFeatureComponent (atomOwner ⟨4859,by decide⟩) 127 (⟨134177903,209715200,by decide,by decide⟩ : ℚ) (⟨56607011,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4859_0_0v (by simp) n4859_0_0t8
private theorem n4859_0_0j9 : SpanFeatureComponent (atomOwner ⟨4859,by decide⟩) 127 (⟨134177903,209715200,by decide,by decide⟩ : ℚ) (⟨56607011,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4859_0_0v (by simp) n4859_0_0t9
private theorem n4859_0_0j4 : SpanFeatureComponent (atomOwner ⟨4859,by decide⟩) 127 (⟨134177903,209715200,by decide,by decide⟩ : ℚ) (⟨56607011,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4859_valid endpointValue4860_valid endpointPass4859_4
private theorem n4859_0_0j10 : SpanFeatureComponent (atomOwner ⟨4859,by decide⟩) 127 (⟨134177903,209715200,by decide,by decide⟩ : ℚ) (⟨56607011,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4859_valid endpointValue4860_valid endpointPass4859_10
theorem atomReplay4859 : Numerics.SpanFeatureBounds (atomOwner ⟨4859,by decide⟩) (atomSpan ⟨4859,by decide⟩) (atomLeft ⟨4859,by decide⟩) (atomRight ⟨4859,by decide⟩) := by
  have hs : atomSpan ⟨4859,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4859,by decide⟩ = (⟨134177903,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4859,by decide⟩ = (⟨56607011,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4859_0_0j0
  · exact n4859_0_0j1
  · exact n4859_0_0j2
  · exact n4859_0_0j3
  · exact n4859_0_0j4
  · exact n4859_0_0j5
  · exact n4859_0_0j6
  · exact n4859_0_0j7
  · exact n4859_0_0j8
  · exact n4859_0_0j9
  · exact n4859_0_0j10
private theorem n4860_0_0j0 : SpanFeatureComponent (atomOwner ⟨4860,by decide⟩) 127 (⟨56607011,88473600,by decide,by decide⟩ : ℚ) (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4860_0_0v (by simp) n4860_0_0t0
private theorem n4860_0_0j1 : SpanFeatureComponent (atomOwner ⟨4860,by decide⟩) 127 (⟨56607011,88473600,by decide,by decide⟩ : ℚ) (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4860_0_0v (by simp) n4860_0_0t1
private theorem n4860_0_0j2 : SpanFeatureComponent (atomOwner ⟨4860,by decide⟩) 127 (⟨56607011,88473600,by decide,by decide⟩ : ℚ) (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4860_0_0v (by simp) n4860_0_0t2
private theorem n4860_0_0j3 : SpanFeatureComponent (atomOwner ⟨4860,by decide⟩) 127 (⟨56607011,88473600,by decide,by decide⟩ : ℚ) (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4860_0_0v (by simp) n4860_0_0t3
private theorem n4860_0_0j5 : SpanFeatureComponent (atomOwner ⟨4860,by decide⟩) 127 (⟨56607011,88473600,by decide,by decide⟩ : ℚ) (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4860_0_0v (by simp) n4860_0_0t5
private theorem n4860_0_0j6 : SpanFeatureComponent (atomOwner ⟨4860,by decide⟩) 127 (⟨56607011,88473600,by decide,by decide⟩ : ℚ) (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4860_0_0v (fun _ => activeSpan127) n4860_0_0t6
private theorem n4860_0_0j7 : SpanFeatureComponent (atomOwner ⟨4860,by decide⟩) 127 (⟨56607011,88473600,by decide,by decide⟩ : ℚ) (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4860_0_0v (by simp) n4860_0_0t7
private theorem n4860_0_0j8 : SpanFeatureComponent (atomOwner ⟨4860,by decide⟩) 127 (⟨56607011,88473600,by decide,by decide⟩ : ℚ) (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4860_0_0v (by simp) n4860_0_0t8
private theorem n4860_0_0j9 : SpanFeatureComponent (atomOwner ⟨4860,by decide⟩) 127 (⟨56607011,88473600,by decide,by decide⟩ : ℚ) (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4860_0_0v (by simp) n4860_0_0t9
private theorem n4860_0_0j4 : SpanFeatureComponent (atomOwner ⟨4860,by decide⟩) 127 (⟨56607011,88473600,by decide,by decide⟩ : ℚ) (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4860_valid endpointValue4861_valid endpointPass4860_4
private theorem n4860_0_0j10 : SpanFeatureComponent (atomOwner ⟨4860,by decide⟩) 127 (⟨56607011,88473600,by decide,by decide⟩ : ℚ) (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4860_valid endpointValue4861_valid endpointPass4860_10
theorem atomReplay4860 : Numerics.SpanFeatureBounds (atomOwner ⟨4860,by decide⟩) (atomSpan ⟨4860,by decide⟩) (atomLeft ⟨4860,by decide⟩) (atomRight ⟨4860,by decide⟩) := by
  have hs : atomSpan ⟨4860,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4860,by decide⟩ = (⟨56607011,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4860,by decide⟩ = (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4860_0_0j0
  · exact n4860_0_0j1
  · exact n4860_0_0j2
  · exact n4860_0_0j3
  · exact n4860_0_0j4
  · exact n4860_0_0j5
  · exact n4860_0_0j6
  · exact n4860_0_0j7
  · exact n4860_0_0j8
  · exact n4860_0_0j9
  · exact n4860_0_0j10
private theorem n4861_0_0j0 : SpanFeatureComponent (atomOwner ⟨4861,by decide⟩) 127 (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) (⟨3354571,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4861_0_0v (by simp) n4861_0_0t0
private theorem n4861_0_0j1 : SpanFeatureComponent (atomOwner ⟨4861,by decide⟩) 127 (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) (⟨3354571,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4861_0_0v (by simp) n4861_0_0t1
private theorem n4861_0_0j2 : SpanFeatureComponent (atomOwner ⟨4861,by decide⟩) 127 (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) (⟨3354571,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4861_0_0v (by simp) n4861_0_0t2
private theorem n4861_0_0j3 : SpanFeatureComponent (atomOwner ⟨4861,by decide⟩) 127 (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) (⟨3354571,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4861_0_0v (by simp) n4861_0_0t3
private theorem n4861_0_0j5 : SpanFeatureComponent (atomOwner ⟨4861,by decide⟩) 127 (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) (⟨3354571,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4861_0_0v (by simp) n4861_0_0t5
private theorem n4861_0_0j6 : SpanFeatureComponent (atomOwner ⟨4861,by decide⟩) 127 (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) (⟨3354571,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4861_0_0v (fun _ => activeSpan127) n4861_0_0t6
private theorem n4861_0_0j7 : SpanFeatureComponent (atomOwner ⟨4861,by decide⟩) 127 (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) (⟨3354571,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4861_0_0v (by simp) n4861_0_0t7
private theorem n4861_0_0j8 : SpanFeatureComponent (atomOwner ⟨4861,by decide⟩) 127 (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) (⟨3354571,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4861_0_0v (by simp) n4861_0_0t8
private theorem n4861_0_0j9 : SpanFeatureComponent (atomOwner ⟨4861,by decide⟩) 127 (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) (⟨3354571,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4861_0_0v (by simp) n4861_0_0t9
private theorem n4861_0_0j4 : SpanFeatureComponent (atomOwner ⟨4861,by decide⟩) 127 (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) (⟨3354571,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4861_valid endpointValue4862_valid endpointPass4861_4
private theorem n4861_0_0j10 : SpanFeatureComponent (atomOwner ⟨4861,by decide⟩) 127 (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) (⟨3354571,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4861_valid endpointValue4862_valid endpointPass4861_10
theorem atomReplay4861 : Numerics.SpanFeatureBounds (atomOwner ⟨4861,by decide⟩) (atomSpan ⟨4861,by decide⟩) (atomLeft ⟨4861,by decide⟩) (atomRight ⟨4861,by decide⟩) := by
  have hs : atomSpan ⟨4861,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4861,by decide⟩ = (⟨3622893139,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4861,by decide⟩ = (⟨3354571,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4861_0_0j0
  · exact n4861_0_0j1
  · exact n4861_0_0j2
  · exact n4861_0_0j3
  · exact n4861_0_0j4
  · exact n4861_0_0j5
  · exact n4861_0_0j6
  · exact n4861_0_0j7
  · exact n4861_0_0j8
  · exact n4861_0_0j9
  · exact n4861_0_0j10
private theorem n4862_0_0j0 : SpanFeatureComponent (atomOwner ⟨4862,by decide⟩) 127 (⟨3354571,5242880,by decide,by decide⟩ : ℚ) (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4862_0_0v (by simp) n4862_0_0t0
private theorem n4862_0_0j1 : SpanFeatureComponent (atomOwner ⟨4862,by decide⟩) 127 (⟨3354571,5242880,by decide,by decide⟩ : ℚ) (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4862_0_0v (by simp) n4862_0_0t1
private theorem n4862_0_0j2 : SpanFeatureComponent (atomOwner ⟨4862,by decide⟩) 127 (⟨3354571,5242880,by decide,by decide⟩ : ℚ) (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4862_0_0v (by simp) n4862_0_0t2
private theorem n4862_0_0j3 : SpanFeatureComponent (atomOwner ⟨4862,by decide⟩) 127 (⟨3354571,5242880,by decide,by decide⟩ : ℚ) (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4862_0_0v (by simp) n4862_0_0t3
private theorem n4862_0_0j5 : SpanFeatureComponent (atomOwner ⟨4862,by decide⟩) 127 (⟨3354571,5242880,by decide,by decide⟩ : ℚ) (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4862_0_0v (by simp) n4862_0_0t5
private theorem n4862_0_0j6 : SpanFeatureComponent (atomOwner ⟨4862,by decide⟩) 127 (⟨3354571,5242880,by decide,by decide⟩ : ℚ) (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4862_0_0v (fun _ => activeSpan127) n4862_0_0t6
private theorem n4862_0_0j7 : SpanFeatureComponent (atomOwner ⟨4862,by decide⟩) 127 (⟨3354571,5242880,by decide,by decide⟩ : ℚ) (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4862_0_0v (by simp) n4862_0_0t7
private theorem n4862_0_0j8 : SpanFeatureComponent (atomOwner ⟨4862,by decide⟩) 127 (⟨3354571,5242880,by decide,by decide⟩ : ℚ) (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4862_0_0v (by simp) n4862_0_0t8
private theorem n4862_0_0j9 : SpanFeatureComponent (atomOwner ⟨4862,by decide⟩) 127 (⟨3354571,5242880,by decide,by decide⟩ : ℚ) (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4862_0_0v (by simp) n4862_0_0t9
private theorem n4862_0_0j4 : SpanFeatureComponent (atomOwner ⟨4862,by decide⟩) 127 (⟨3354571,5242880,by decide,by decide⟩ : ℚ) (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4862_valid endpointValue4863_valid endpointPass4862_4
private theorem n4862_0_0j10 : SpanFeatureComponent (atomOwner ⟨4862,by decide⟩) 127 (⟨3354571,5242880,by decide,by decide⟩ : ℚ) (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4862_valid endpointValue4863_valid endpointPass4862_10
theorem atomReplay4862 : Numerics.SpanFeatureBounds (atomOwner ⟨4862,by decide⟩) (atomSpan ⟨4862,by decide⟩) (atomLeft ⟨4862,by decide⟩) (atomRight ⟨4862,by decide⟩) := by
  have hs : atomSpan ⟨4862,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4862,by decide⟩ = (⟨3354571,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4862,by decide⟩ = (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4862_0_0j0
  · exact n4862_0_0j1
  · exact n4862_0_0j2
  · exact n4862_0_0j3
  · exact n4862_0_0j4
  · exact n4862_0_0j5
  · exact n4862_0_0j6
  · exact n4862_0_0j7
  · exact n4862_0_0j8
  · exact n4862_0_0j9
  · exact n4862_0_0j10
private theorem n4863_0_0j0 : SpanFeatureComponent (atomOwner ⟨4863,by decide⟩) 127 (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) (⟨7076213,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4863_0_0v (by simp) n4863_0_0t0
private theorem n4863_0_0j1 : SpanFeatureComponent (atomOwner ⟨4863,by decide⟩) 127 (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) (⟨7076213,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4863_0_0v (by simp) n4863_0_0t1
private theorem n4863_0_0j2 : SpanFeatureComponent (atomOwner ⟨4863,by decide⟩) 127 (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) (⟨7076213,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4863_0_0v (by simp) n4863_0_0t2
private theorem n4863_0_0j3 : SpanFeatureComponent (atomOwner ⟨4863,by decide⟩) 127 (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) (⟨7076213,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4863_0_0v (by simp) n4863_0_0t3
private theorem n4863_0_0j5 : SpanFeatureComponent (atomOwner ⟨4863,by decide⟩) 127 (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) (⟨7076213,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4863_0_0v (by simp) n4863_0_0t5
private theorem n4863_0_0j6 : SpanFeatureComponent (atomOwner ⟨4863,by decide⟩) 127 (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) (⟨7076213,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4863_0_0v (fun _ => activeSpan127) n4863_0_0t6
private theorem n4863_0_0j7 : SpanFeatureComponent (atomOwner ⟨4863,by decide⟩) 127 (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) (⟨7076213,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4863_0_0v (by simp) n4863_0_0t7
private theorem n4863_0_0j8 : SpanFeatureComponent (atomOwner ⟨4863,by decide⟩) 127 (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) (⟨7076213,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4863_0_0v (by simp) n4863_0_0t8
private theorem n4863_0_0j9 : SpanFeatureComponent (atomOwner ⟨4863,by decide⟩) 127 (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) (⟨7076213,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4863_0_0v (by simp) n4863_0_0t9
private theorem n4863_0_0j4 : SpanFeatureComponent (atomOwner ⟨4863,by decide⟩) 127 (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) (⟨7076213,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4863_valid endpointValue4864_valid endpointPass4863_4
private theorem n4863_0_0j10 : SpanFeatureComponent (atomOwner ⟨4863,by decide⟩) 127 (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) (⟨7076213,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4863_valid endpointValue4864_valid endpointPass4863_10
theorem atomReplay4863 : Numerics.SpanFeatureBounds (atomOwner ⟨4863,by decide⟩) (atomSpan ⟨4863,by decide⟩) (atomLeft ⟨4863,by decide⟩) (atomRight ⟨4863,by decide⟩) := by
  have hs : atomSpan ⟨4863,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4863,by decide⟩ = (⟨3622979321,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4863,by decide⟩ = (⟨7076213,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4863_0_0j0
  · exact n4863_0_0j1
  · exact n4863_0_0j2
  · exact n4863_0_0j3
  · exact n4863_0_0j4
  · exact n4863_0_0j5
  · exact n4863_0_0j6
  · exact n4863_0_0j7
  · exact n4863_0_0j8
  · exact n4863_0_0j9
  · exact n4863_0_0j10

theorem replayPart151 : CoversIndices AtomReplayed 4832 4864 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4832 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4832
  · intro h
    exact atomReplay4833
  · intro h
    exact atomReplay4834
  · intro h
    exact atomReplay4835
  · intro h
    exact atomReplay4836
  · intro h
    exact atomReplay4837
  · intro h
    exact atomReplay4838
  · intro h
    exact atomReplay4839
  · intro h
    exact atomReplay4840
  · intro h
    exact atomReplay4841
  · intro h
    exact atomReplay4842
  · intro h
    exact atomReplay4843
  · intro h
    exact atomReplay4844
  · intro h
    exact atomReplay4845
  · intro h
    exact atomReplay4846
  · intro h
    exact atomReplay4847
  · intro h
    exact atomReplay4848
  · intro h
    exact atomReplay4849
  · intro h
    exact atomReplay4850
  · intro h
    exact atomReplay4851
  · intro h
    exact atomReplay4852
  · intro h
    exact atomReplay4853
  · intro h
    exact atomReplay4854
  · intro h
    exact atomReplay4855
  · intro h
    exact atomReplay4856
  · intro h
    exact atomReplay4857
  · intro h
    exact atomReplay4858
  · intro h
    exact atomReplay4859
  · intro h
    exact atomReplay4860
  · intro h
    exact atomReplay4861
  · intro h
    exact atomReplay4862
  · intro h
    exact atomReplay4863
end Frankl.CertificateFeature
