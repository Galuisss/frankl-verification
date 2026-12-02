import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part179
import Frankl.CertificateFeatureReplay.Part177
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5728_0_0j0 : SpanFeatureComponent (atomOwner ⟨5728,by decide⟩) 129 (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5728_0_0v (by simp) n5728_0_0t0
private theorem n5728_0_0j1 : SpanFeatureComponent (atomOwner ⟨5728,by decide⟩) 129 (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5728_0_0v (by simp) n5728_0_0t1
private theorem n5728_0_0j2 : SpanFeatureComponent (atomOwner ⟨5728,by decide⟩) 129 (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5728_0_0v (by simp) n5728_0_0t2
private theorem n5728_0_0j3 : SpanFeatureComponent (atomOwner ⟨5728,by decide⟩) 129 (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5728_0_0v (by simp) n5728_0_0t3
private theorem n5728_0_0j5 : SpanFeatureComponent (atomOwner ⟨5728,by decide⟩) 129 (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5728_0_0v (by simp) n5728_0_0t5
private theorem n5728_0_0j6 : SpanFeatureComponent (atomOwner ⟨5728,by decide⟩) 129 (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5728_0_0v (fun _ => activeSpan129) n5728_0_0t6
private theorem n5728_0_0j7 : SpanFeatureComponent (atomOwner ⟨5728,by decide⟩) 129 (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5728_0_0v (by simp) n5728_0_0t7
private theorem n5728_0_0j8 : SpanFeatureComponent (atomOwner ⟨5728,by decide⟩) 129 (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5728_0_0v (by simp) n5728_0_0t8
private theorem n5728_0_0j9 : SpanFeatureComponent (atomOwner ⟨5728,by decide⟩) 129 (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5728_0_0v (by simp) n5728_0_0t9
private theorem n5728_0_0j4 : SpanFeatureComponent (atomOwner ⟨5728,by decide⟩) 129 (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5728_valid endpointValue5729_valid endpointPass5728_4
private theorem n5728_0_0j10 : SpanFeatureComponent (atomOwner ⟨5728,by decide⟩) 129 (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5728_valid endpointValue5729_valid endpointPass5728_10
theorem atomReplay5728 : Numerics.SpanFeatureBounds (atomOwner ⟨5728,by decide⟩) (atomSpan ⟨5728,by decide⟩) (atomLeft ⟨5728,by decide⟩) (atomRight ⟨5728,by decide⟩) := by
  have hs : atomSpan ⟨5728,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5728,by decide⟩ = (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5728,by decide⟩ = (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5728_0_0j0
  · exact n5728_0_0j1
  · exact n5728_0_0j2
  · exact n5728_0_0j3
  · exact n5728_0_0j4
  · exact n5728_0_0j5
  · exact n5728_0_0j6
  · exact n5728_0_0j7
  · exact n5728_0_0j8
  · exact n5728_0_0j9
  · exact n5728_0_0j10
private theorem n5729_0_0j0 : SpanFeatureComponent (atomOwner ⟨5729,by decide⟩) 129 (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5729_0_0v (by simp) n5729_0_0t0
private theorem n5729_0_0j1 : SpanFeatureComponent (atomOwner ⟨5729,by decide⟩) 129 (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5729_0_0v (by simp) n5729_0_0t1
private theorem n5729_0_0j2 : SpanFeatureComponent (atomOwner ⟨5729,by decide⟩) 129 (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5729_0_0v (by simp) n5729_0_0t2
private theorem n5729_0_0j3 : SpanFeatureComponent (atomOwner ⟨5729,by decide⟩) 129 (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5729_0_0v (by simp) n5729_0_0t3
private theorem n5729_0_0j5 : SpanFeatureComponent (atomOwner ⟨5729,by decide⟩) 129 (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5729_0_0v (by simp) n5729_0_0t5
private theorem n5729_0_0j6 : SpanFeatureComponent (atomOwner ⟨5729,by decide⟩) 129 (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5729_0_0v (fun _ => activeSpan129) n5729_0_0t6
private theorem n5729_0_0j7 : SpanFeatureComponent (atomOwner ⟨5729,by decide⟩) 129 (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5729_0_0v (by simp) n5729_0_0t7
private theorem n5729_0_0j8 : SpanFeatureComponent (atomOwner ⟨5729,by decide⟩) 129 (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5729_0_0v (by simp) n5729_0_0t8
private theorem n5729_0_0j9 : SpanFeatureComponent (atomOwner ⟨5729,by decide⟩) 129 (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5729_0_0v (by simp) n5729_0_0t9
private theorem n5729_0_0j4 : SpanFeatureComponent (atomOwner ⟨5729,by decide⟩) 129 (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5729_valid endpointValue5730_valid endpointPass5729_4
private theorem n5729_0_0j10 : SpanFeatureComponent (atomOwner ⟨5729,by decide⟩) 129 (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5729_valid endpointValue5730_valid endpointPass5729_10
theorem atomReplay5729 : Numerics.SpanFeatureBounds (atomOwner ⟨5729,by decide⟩) (atomSpan ⟨5729,by decide⟩) (atomLeft ⟨5729,by decide⟩) (atomRight ⟨5729,by decide⟩) := by
  have hs : atomSpan ⟨5729,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5729,by decide⟩ = (⟨732334007,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5729,by decide⟩ = (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5729_0_0j0
  · exact n5729_0_0j1
  · exact n5729_0_0j2
  · exact n5729_0_0j3
  · exact n5729_0_0j4
  · exact n5729_0_0j5
  · exact n5729_0_0j6
  · exact n5729_0_0j7
  · exact n5729_0_0j8
  · exact n5729_0_0j9
  · exact n5729_0_0j10
private theorem n5730_0_0j0 : SpanFeatureComponent (atomOwner ⟨5730,by decide⟩) 129 (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) (⟨16952663,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5730_0_0v (by simp) n5730_0_0t0
private theorem n5730_0_0j1 : SpanFeatureComponent (atomOwner ⟨5730,by decide⟩) 129 (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) (⟨16952663,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5730_0_0v (by simp) n5730_0_0t1
private theorem n5730_0_0j2 : SpanFeatureComponent (atomOwner ⟨5730,by decide⟩) 129 (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) (⟨16952663,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5730_0_0v (by simp) n5730_0_0t2
private theorem n5730_0_0j3 : SpanFeatureComponent (atomOwner ⟨5730,by decide⟩) 129 (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) (⟨16952663,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5730_0_0v (by simp) n5730_0_0t3
private theorem n5730_0_0j5 : SpanFeatureComponent (atomOwner ⟨5730,by decide⟩) 129 (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) (⟨16952663,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5730_0_0v (by simp) n5730_0_0t5
private theorem n5730_0_0j6 : SpanFeatureComponent (atomOwner ⟨5730,by decide⟩) 129 (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) (⟨16952663,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5730_0_0v (fun _ => activeSpan129) n5730_0_0t6
private theorem n5730_0_0j7 : SpanFeatureComponent (atomOwner ⟨5730,by decide⟩) 129 (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) (⟨16952663,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5730_0_0v (by simp) n5730_0_0t7
private theorem n5730_0_0j8 : SpanFeatureComponent (atomOwner ⟨5730,by decide⟩) 129 (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) (⟨16952663,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5730_0_0v (by simp) n5730_0_0t8
private theorem n5730_0_0j9 : SpanFeatureComponent (atomOwner ⟨5730,by decide⟩) 129 (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) (⟨16952663,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5730_0_0v (by simp) n5730_0_0t9
private theorem n5730_0_0j4 : SpanFeatureComponent (atomOwner ⟨5730,by decide⟩) 129 (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) (⟨16952663,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5730_valid endpointValue5731_valid endpointPass5730_4
private theorem n5730_0_0j10 : SpanFeatureComponent (atomOwner ⟨5730,by decide⟩) 129 (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) (⟨16952663,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5730_valid endpointValue5731_valid endpointPass5730_10
theorem atomReplay5730 : Numerics.SpanFeatureBounds (atomOwner ⟨5730,by decide⟩) (atomSpan ⟨5730,by decide⟩) (atomLeft ⟨5730,by decide⟩) (atomRight ⟨5730,by decide⟩) := by
  have hs : atomSpan ⟨5730,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5730,by decide⟩ = (⟨29293780717,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5730,by decide⟩ = (⟨16952663,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5730_0_0j0
  · exact n5730_0_0j1
  · exact n5730_0_0j2
  · exact n5730_0_0j3
  · exact n5730_0_0j4
  · exact n5730_0_0j5
  · exact n5730_0_0j6
  · exact n5730_0_0j7
  · exact n5730_0_0j8
  · exact n5730_0_0j9
  · exact n5730_0_0j10
private theorem n5731_0_0j0 : SpanFeatureComponent (atomOwner ⟨5731,by decide⟩) 129 (⟨16952663,26214400,by decide,by decide⟩ : ℚ) (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5731_0_0v (by simp) n5731_0_0t0
private theorem n5731_0_0j1 : SpanFeatureComponent (atomOwner ⟨5731,by decide⟩) 129 (⟨16952663,26214400,by decide,by decide⟩ : ℚ) (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5731_0_0v (by simp) n5731_0_0t1
private theorem n5731_0_0j2 : SpanFeatureComponent (atomOwner ⟨5731,by decide⟩) 129 (⟨16952663,26214400,by decide,by decide⟩ : ℚ) (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5731_0_0v (by simp) n5731_0_0t2
private theorem n5731_0_0j3 : SpanFeatureComponent (atomOwner ⟨5731,by decide⟩) 129 (⟨16952663,26214400,by decide,by decide⟩ : ℚ) (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5731_0_0v (by simp) n5731_0_0t3
private theorem n5731_0_0j5 : SpanFeatureComponent (atomOwner ⟨5731,by decide⟩) 129 (⟨16952663,26214400,by decide,by decide⟩ : ℚ) (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5731_0_0v (by simp) n5731_0_0t5
private theorem n5731_0_0j6 : SpanFeatureComponent (atomOwner ⟨5731,by decide⟩) 129 (⟨16952663,26214400,by decide,by decide⟩ : ℚ) (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5731_0_0v (fun _ => activeSpan129) n5731_0_0t6
private theorem n5731_0_0j7 : SpanFeatureComponent (atomOwner ⟨5731,by decide⟩) 129 (⟨16952663,26214400,by decide,by decide⟩ : ℚ) (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5731_0_0v (by simp) n5731_0_0t7
private theorem n5731_0_0j8 : SpanFeatureComponent (atomOwner ⟨5731,by decide⟩) 129 (⟨16952663,26214400,by decide,by decide⟩ : ℚ) (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5731_0_0v (by simp) n5731_0_0t8
private theorem n5731_0_0j9 : SpanFeatureComponent (atomOwner ⟨5731,by decide⟩) 129 (⟨16952663,26214400,by decide,by decide⟩ : ℚ) (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5731_0_0v (by simp) n5731_0_0t9
private theorem n5731_0_0j4 : SpanFeatureComponent (atomOwner ⟨5731,by decide⟩) 129 (⟨16952663,26214400,by decide,by decide⟩ : ℚ) (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5731_valid endpointValue5732_valid endpointPass5731_4
private theorem n5731_0_0j10 : SpanFeatureComponent (atomOwner ⟨5731,by decide⟩) 129 (⟨16952663,26214400,by decide,by decide⟩ : ℚ) (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5731_valid endpointValue5732_valid endpointPass5731_10
theorem atomReplay5731 : Numerics.SpanFeatureBounds (atomOwner ⟨5731,by decide⟩) (atomSpan ⟨5731,by decide⟩) (atomLeft ⟨5731,by decide⟩) (atomRight ⟨5731,by decide⟩) := by
  have hs : atomSpan ⟨5731,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5731,by decide⟩ = (⟨16952663,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5731,by decide⟩ = (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5731_0_0j0
  · exact n5731_0_0j1
  · exact n5731_0_0j2
  · exact n5731_0_0j3
  · exact n5731_0_0j4
  · exact n5731_0_0j5
  · exact n5731_0_0j6
  · exact n5731_0_0j7
  · exact n5731_0_0j8
  · exact n5731_0_0j9
  · exact n5731_0_0j10
private theorem n5732_0_0j0 : SpanFeatureComponent (atomOwner ⟨5732,by decide⟩) 129 (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5732_0_0v (by simp) n5732_0_0t0
private theorem n5732_0_0j1 : SpanFeatureComponent (atomOwner ⟨5732,by decide⟩) 129 (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5732_0_0v (by simp) n5732_0_0t1
private theorem n5732_0_0j2 : SpanFeatureComponent (atomOwner ⟨5732,by decide⟩) 129 (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5732_0_0v (by simp) n5732_0_0t2
private theorem n5732_0_0j3 : SpanFeatureComponent (atomOwner ⟨5732,by decide⟩) 129 (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5732_0_0v (by simp) n5732_0_0t3
private theorem n5732_0_0j5 : SpanFeatureComponent (atomOwner ⟨5732,by decide⟩) 129 (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5732_0_0v (by simp) n5732_0_0t5
private theorem n5732_0_0j6 : SpanFeatureComponent (atomOwner ⟨5732,by decide⟩) 129 (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5732_0_0v (fun _ => activeSpan129) n5732_0_0t6
private theorem n5732_0_0j7 : SpanFeatureComponent (atomOwner ⟨5732,by decide⟩) 129 (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5732_0_0v (by simp) n5732_0_0t7
private theorem n5732_0_0j8 : SpanFeatureComponent (atomOwner ⟨5732,by decide⟩) 129 (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5732_0_0v (by simp) n5732_0_0t8
private theorem n5732_0_0j9 : SpanFeatureComponent (atomOwner ⟨5732,by decide⟩) 129 (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5732_0_0v (by simp) n5732_0_0t9
private theorem n5732_0_0j4 : SpanFeatureComponent (atomOwner ⟨5732,by decide⟩) 129 (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5732_valid endpointValue5733_valid endpointPass5732_4
private theorem n5732_0_0j10 : SpanFeatureComponent (atomOwner ⟨5732,by decide⟩) 129 (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5732_valid endpointValue5733_valid endpointPass5732_10
theorem atomReplay5732 : Numerics.SpanFeatureBounds (atomOwner ⟨5732,by decide⟩) (atomSpan ⟨5732,by decide⟩) (atomLeft ⟨5732,by decide⟩) (atomRight ⟨5732,by decide⟩) := by
  have hs : atomSpan ⟨5732,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5732,by decide⟩ = (⟨5858924623,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5732,by decide⟩ = (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5732_0_0j0
  · exact n5732_0_0j1
  · exact n5732_0_0j2
  · exact n5732_0_0j3
  · exact n5732_0_0j4
  · exact n5732_0_0j5
  · exact n5732_0_0j6
  · exact n5732_0_0j7
  · exact n5732_0_0j8
  · exact n5732_0_0j9
  · exact n5732_0_0j10
private theorem n5733_0_0j0 : SpanFeatureComponent (atomOwner ⟨5733,by decide⟩) 129 (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) (⟨217003463,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5733_0_0v (by simp) n5733_0_0t0
private theorem n5733_0_0j1 : SpanFeatureComponent (atomOwner ⟨5733,by decide⟩) 129 (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) (⟨217003463,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5733_0_0v (by simp) n5733_0_0t1
private theorem n5733_0_0j2 : SpanFeatureComponent (atomOwner ⟨5733,by decide⟩) 129 (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) (⟨217003463,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5733_0_0v (by simp) n5733_0_0t2
private theorem n5733_0_0j3 : SpanFeatureComponent (atomOwner ⟨5733,by decide⟩) 129 (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) (⟨217003463,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5733_0_0v (by simp) n5733_0_0t3
private theorem n5733_0_0j5 : SpanFeatureComponent (atomOwner ⟨5733,by decide⟩) 129 (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) (⟨217003463,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5733_0_0v (by simp) n5733_0_0t5
private theorem n5733_0_0j6 : SpanFeatureComponent (atomOwner ⟨5733,by decide⟩) 129 (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) (⟨217003463,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5733_0_0v (fun _ => activeSpan129) n5733_0_0t6
private theorem n5733_0_0j7 : SpanFeatureComponent (atomOwner ⟨5733,by decide⟩) 129 (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) (⟨217003463,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5733_0_0v (by simp) n5733_0_0t7
private theorem n5733_0_0j8 : SpanFeatureComponent (atomOwner ⟨5733,by decide⟩) 129 (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) (⟨217003463,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5733_0_0v (by simp) n5733_0_0t8
private theorem n5733_0_0j9 : SpanFeatureComponent (atomOwner ⟨5733,by decide⟩) 129 (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) (⟨217003463,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5733_0_0v (by simp) n5733_0_0t9
private theorem n5733_0_0j4 : SpanFeatureComponent (atomOwner ⟨5733,by decide⟩) 129 (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) (⟨217003463,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5733_valid endpointValue5734_valid endpointPass5733_4
private theorem n5733_0_0j10 : SpanFeatureComponent (atomOwner ⟨5733,by decide⟩) 129 (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) (⟨217003463,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5733_valid endpointValue5734_valid endpointPass5733_10
theorem atomReplay5733 : Numerics.SpanFeatureBounds (atomOwner ⟨5733,by decide⟩) (atomSpan ⟨5733,by decide⟩) (atomLeft ⟨5733,by decide⟩) (atomRight ⟨5733,by decide⟩) := by
  have hs : atomSpan ⟨5733,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5733,by decide⟩ = (⟨3661880633,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5733,by decide⟩ = (⟨217003463,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5733_0_0j0
  · exact n5733_0_0j1
  · exact n5733_0_0j2
  · exact n5733_0_0j3
  · exact n5733_0_0j4
  · exact n5733_0_0j5
  · exact n5733_0_0j6
  · exact n5733_0_0j7
  · exact n5733_0_0j8
  · exact n5733_0_0j9
  · exact n5733_0_0j10
private theorem n5734_0_0j0 : SpanFeatureComponent (atomOwner ⟨5734,by decide⟩) 129 (⟨217003463,335544320,by decide,by decide⟩ : ℚ) (⟨7152317,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5734_0_0v (by simp) n5734_0_0t0
private theorem n5734_0_0j1 : SpanFeatureComponent (atomOwner ⟨5734,by decide⟩) 129 (⟨217003463,335544320,by decide,by decide⟩ : ℚ) (⟨7152317,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5734_0_0v (by simp) n5734_0_0t1
private theorem n5734_0_0j2 : SpanFeatureComponent (atomOwner ⟨5734,by decide⟩) 129 (⟨217003463,335544320,by decide,by decide⟩ : ℚ) (⟨7152317,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5734_0_0v (by simp) n5734_0_0t2
private theorem n5734_0_0j3 : SpanFeatureComponent (atomOwner ⟨5734,by decide⟩) 129 (⟨217003463,335544320,by decide,by decide⟩ : ℚ) (⟨7152317,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5734_0_0v (by simp) n5734_0_0t3
private theorem n5734_0_0j5 : SpanFeatureComponent (atomOwner ⟨5734,by decide⟩) 129 (⟨217003463,335544320,by decide,by decide⟩ : ℚ) (⟨7152317,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5734_0_0v (by simp) n5734_0_0t5
private theorem n5734_0_0j6 : SpanFeatureComponent (atomOwner ⟨5734,by decide⟩) 129 (⟨217003463,335544320,by decide,by decide⟩ : ℚ) (⟨7152317,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5734_0_0v (fun _ => activeSpan129) n5734_0_0t6
private theorem n5734_0_0j7 : SpanFeatureComponent (atomOwner ⟨5734,by decide⟩) 129 (⟨217003463,335544320,by decide,by decide⟩ : ℚ) (⟨7152317,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5734_0_0v (by simp) n5734_0_0t7
private theorem n5734_0_0j8 : SpanFeatureComponent (atomOwner ⟨5734,by decide⟩) 129 (⟨217003463,335544320,by decide,by decide⟩ : ℚ) (⟨7152317,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5734_0_0v (by simp) n5734_0_0t8
private theorem n5734_0_0j9 : SpanFeatureComponent (atomOwner ⟨5734,by decide⟩) 129 (⟨217003463,335544320,by decide,by decide⟩ : ℚ) (⟨7152317,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5734_0_0v (by simp) n5734_0_0t9
private theorem n5734_0_0j4 : SpanFeatureComponent (atomOwner ⟨5734,by decide⟩) 129 (⟨217003463,335544320,by decide,by decide⟩ : ℚ) (⟨7152317,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5734_valid endpointValue5735_valid endpointPass5734_4
private theorem n5734_0_0j10 : SpanFeatureComponent (atomOwner ⟨5734,by decide⟩) 129 (⟨217003463,335544320,by decide,by decide⟩ : ℚ) (⟨7152317,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5734_valid endpointValue5735_valid endpointPass5734_10
theorem atomReplay5734 : Numerics.SpanFeatureBounds (atomOwner ⟨5734,by decide⟩) (atomSpan ⟨5734,by decide⟩) (atomLeft ⟨5734,by decide⟩) (atomRight ⟨5734,by decide⟩) := by
  have hs : atomSpan ⟨5734,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5734,by decide⟩ = (⟨217003463,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5734,by decide⟩ = (⟨7152317,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5734_0_0j0
  · exact n5734_0_0j1
  · exact n5734_0_0j2
  · exact n5734_0_0j3
  · exact n5734_0_0j4
  · exact n5734_0_0j5
  · exact n5734_0_0j6
  · exact n5734_0_0j7
  · exact n5734_0_0j8
  · exact n5734_0_0j9
  · exact n5734_0_0j10
private theorem n5735_0_0j0 : SpanFeatureComponent (atomOwner ⟨5735,by decide⟩) 129 (⟨7152317,11059200,by decide,by decide⟩ : ℚ) (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5735_0_0v (by simp) n5735_0_0t0
private theorem n5735_0_0j1 : SpanFeatureComponent (atomOwner ⟨5735,by decide⟩) 129 (⟨7152317,11059200,by decide,by decide⟩ : ℚ) (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5735_0_0v (by simp) n5735_0_0t1
private theorem n5735_0_0j2 : SpanFeatureComponent (atomOwner ⟨5735,by decide⟩) 129 (⟨7152317,11059200,by decide,by decide⟩ : ℚ) (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5735_0_0v (by simp) n5735_0_0t2
private theorem n5735_0_0j3 : SpanFeatureComponent (atomOwner ⟨5735,by decide⟩) 129 (⟨7152317,11059200,by decide,by decide⟩ : ℚ) (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5735_0_0v (by simp) n5735_0_0t3
private theorem n5735_0_0j5 : SpanFeatureComponent (atomOwner ⟨5735,by decide⟩) 129 (⟨7152317,11059200,by decide,by decide⟩ : ℚ) (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5735_0_0v (by simp) n5735_0_0t5
private theorem n5735_0_0j6 : SpanFeatureComponent (atomOwner ⟨5735,by decide⟩) 129 (⟨7152317,11059200,by decide,by decide⟩ : ℚ) (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5735_0_0v (fun _ => activeSpan129) n5735_0_0t6
private theorem n5735_0_0j7 : SpanFeatureComponent (atomOwner ⟨5735,by decide⟩) 129 (⟨7152317,11059200,by decide,by decide⟩ : ℚ) (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5735_0_0v (by simp) n5735_0_0t7
private theorem n5735_0_0j8 : SpanFeatureComponent (atomOwner ⟨5735,by decide⟩) 129 (⟨7152317,11059200,by decide,by decide⟩ : ℚ) (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5735_0_0v (by simp) n5735_0_0t8
private theorem n5735_0_0j9 : SpanFeatureComponent (atomOwner ⟨5735,by decide⟩) 129 (⟨7152317,11059200,by decide,by decide⟩ : ℚ) (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5735_0_0v (by simp) n5735_0_0t9
private theorem n5735_0_0j4 : SpanFeatureComponent (atomOwner ⟨5735,by decide⟩) 129 (⟨7152317,11059200,by decide,by decide⟩ : ℚ) (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5735_valid endpointValue5736_valid endpointPass5735_4
private theorem n5735_0_0j10 : SpanFeatureComponent (atomOwner ⟨5735,by decide⟩) 129 (⟨7152317,11059200,by decide,by decide⟩ : ℚ) (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5735_valid endpointValue5736_valid endpointPass5735_10
theorem atomReplay5735 : Numerics.SpanFeatureBounds (atomOwner ⟨5735,by decide⟩) (atomSpan ⟨5735,by decide⟩) (atomLeft ⟨5735,by decide⟩) (atomRight ⟨5735,by decide⟩) := by
  have hs : atomSpan ⟨5735,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5735,by decide⟩ = (⟨7152317,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5735,by decide⟩ = (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5735_0_0j0
  · exact n5735_0_0j1
  · exact n5735_0_0j2
  · exact n5735_0_0j3
  · exact n5735_0_0j4
  · exact n5735_0_0j5
  · exact n5735_0_0j6
  · exact n5735_0_0j7
  · exact n5735_0_0j8
  · exact n5735_0_0j9
  · exact n5735_0_0j10
private theorem n5736_0_0j0 : SpanFeatureComponent (atomOwner ⟨5736,by decide⟩) 129 (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) (⟨27126609,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5736_0_0v (by simp) n5736_0_0t0
private theorem n5736_0_0j1 : SpanFeatureComponent (atomOwner ⟨5736,by decide⟩) 129 (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) (⟨27126609,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5736_0_0v (by simp) n5736_0_0t1
private theorem n5736_0_0j2 : SpanFeatureComponent (atomOwner ⟨5736,by decide⟩) 129 (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) (⟨27126609,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5736_0_0v (by simp) n5736_0_0t2
private theorem n5736_0_0j3 : SpanFeatureComponent (atomOwner ⟨5736,by decide⟩) 129 (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) (⟨27126609,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5736_0_0v (by simp) n5736_0_0t3
private theorem n5736_0_0j5 : SpanFeatureComponent (atomOwner ⟨5736,by decide⟩) 129 (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) (⟨27126609,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5736_0_0v (by simp) n5736_0_0t5
private theorem n5736_0_0j6 : SpanFeatureComponent (atomOwner ⟨5736,by decide⟩) 129 (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) (⟨27126609,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5736_0_0v (fun _ => activeSpan129) n5736_0_0t6
private theorem n5736_0_0j7 : SpanFeatureComponent (atomOwner ⟨5736,by decide⟩) 129 (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) (⟨27126609,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5736_0_0v (by simp) n5736_0_0t7
private theorem n5736_0_0j8 : SpanFeatureComponent (atomOwner ⟨5736,by decide⟩) 129 (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) (⟨27126609,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5736_0_0v (by simp) n5736_0_0t8
private theorem n5736_0_0j9 : SpanFeatureComponent (atomOwner ⟨5736,by decide⟩) 129 (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) (⟨27126609,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5736_0_0v (by simp) n5736_0_0t9
private theorem n5736_0_0j4 : SpanFeatureComponent (atomOwner ⟨5736,by decide⟩) 129 (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) (⟨27126609,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5736_valid endpointValue5737_valid endpointPass5736_4
private theorem n5736_0_0j10 : SpanFeatureComponent (atomOwner ⟨5736,by decide⟩) 129 (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) (⟨27126609,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5736_valid endpointValue5737_valid endpointPass5736_10
theorem atomReplay5736 : Numerics.SpanFeatureBounds (atomOwner ⟨5736,by decide⟩) (atomSpan ⟨5736,by decide⟩) (atomLeft ⟨5736,by decide⟩) (atomRight ⟨5736,by decide⟩) := by
  have hs : atomSpan ⟨5736,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5736,by decide⟩ = (⟨29296313839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5736,by decide⟩ = (⟨27126609,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5736_0_0j0
  · exact n5736_0_0j1
  · exact n5736_0_0j2
  · exact n5736_0_0j3
  · exact n5736_0_0j4
  · exact n5736_0_0j5
  · exact n5736_0_0j6
  · exact n5736_0_0j7
  · exact n5736_0_0j8
  · exact n5736_0_0j9
  · exact n5736_0_0j10
private theorem n5737_0_0j0 : SpanFeatureComponent (atomOwner ⟨5737,by decide⟩) 129 (⟨27126609,41943040,by decide,by decide⟩ : ℚ) (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5737_0_0v (by simp) n5737_0_0t0
private theorem n5737_0_0j1 : SpanFeatureComponent (atomOwner ⟨5737,by decide⟩) 129 (⟨27126609,41943040,by decide,by decide⟩ : ℚ) (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5737_0_0v (by simp) n5737_0_0t1
private theorem n5737_0_0j2 : SpanFeatureComponent (atomOwner ⟨5737,by decide⟩) 129 (⟨27126609,41943040,by decide,by decide⟩ : ℚ) (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5737_0_0v (by simp) n5737_0_0t2
private theorem n5737_0_0j3 : SpanFeatureComponent (atomOwner ⟨5737,by decide⟩) 129 (⟨27126609,41943040,by decide,by decide⟩ : ℚ) (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5737_0_0v (by simp) n5737_0_0t3
private theorem n5737_0_0j5 : SpanFeatureComponent (atomOwner ⟨5737,by decide⟩) 129 (⟨27126609,41943040,by decide,by decide⟩ : ℚ) (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5737_0_0v (by simp) n5737_0_0t5
private theorem n5737_0_0j6 : SpanFeatureComponent (atomOwner ⟨5737,by decide⟩) 129 (⟨27126609,41943040,by decide,by decide⟩ : ℚ) (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5737_0_0v (fun _ => activeSpan129) n5737_0_0t6
private theorem n5737_0_0j7 : SpanFeatureComponent (atomOwner ⟨5737,by decide⟩) 129 (⟨27126609,41943040,by decide,by decide⟩ : ℚ) (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5737_0_0v (by simp) n5737_0_0t7
private theorem n5737_0_0j8 : SpanFeatureComponent (atomOwner ⟨5737,by decide⟩) 129 (⟨27126609,41943040,by decide,by decide⟩ : ℚ) (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5737_0_0v (by simp) n5737_0_0t8
private theorem n5737_0_0j9 : SpanFeatureComponent (atomOwner ⟨5737,by decide⟩) 129 (⟨27126609,41943040,by decide,by decide⟩ : ℚ) (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5737_0_0v (by simp) n5737_0_0t9
private theorem n5737_0_0j4 : SpanFeatureComponent (atomOwner ⟨5737,by decide⟩) 129 (⟨27126609,41943040,by decide,by decide⟩ : ℚ) (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5737_valid endpointValue5738_valid endpointPass5737_4
private theorem n5737_0_0j10 : SpanFeatureComponent (atomOwner ⟨5737,by decide⟩) 129 (⟨27126609,41943040,by decide,by decide⟩ : ℚ) (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5737_valid endpointValue5738_valid endpointPass5737_10
theorem atomReplay5737 : Numerics.SpanFeatureBounds (atomOwner ⟨5737,by decide⟩) (atomSpan ⟨5737,by decide⟩) (atomLeft ⟨5737,by decide⟩) (atomRight ⟨5737,by decide⟩) := by
  have hs : atomSpan ⟨5737,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5737,by decide⟩ = (⟨27126609,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5737,by decide⟩ = (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5737_0_0j0
  · exact n5737_0_0j1
  · exact n5737_0_0j2
  · exact n5737_0_0j3
  · exact n5737_0_0j4
  · exact n5737_0_0j5
  · exact n5737_0_0j6
  · exact n5737_0_0j7
  · exact n5737_0_0j8
  · exact n5737_0_0j9
  · exact n5737_0_0j10
private theorem n5738_0_0j0 : SpanFeatureComponent (atomOwner ⟨5738,by decide⟩) 129 (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) (⟨91554959,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5738_0_0v (by simp) n5738_0_0t0
private theorem n5738_0_0j1 : SpanFeatureComponent (atomOwner ⟨5738,by decide⟩) 129 (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) (⟨91554959,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5738_0_0v (by simp) n5738_0_0t1
private theorem n5738_0_0j2 : SpanFeatureComponent (atomOwner ⟨5738,by decide⟩) 129 (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) (⟨91554959,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5738_0_0v (by simp) n5738_0_0t2
private theorem n5738_0_0j3 : SpanFeatureComponent (atomOwner ⟨5738,by decide⟩) 129 (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) (⟨91554959,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5738_0_0v (by simp) n5738_0_0t3
private theorem n5738_0_0j5 : SpanFeatureComponent (atomOwner ⟨5738,by decide⟩) 129 (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) (⟨91554959,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5738_0_0v (by simp) n5738_0_0t5
private theorem n5738_0_0j6 : SpanFeatureComponent (atomOwner ⟨5738,by decide⟩) 129 (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) (⟨91554959,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5738_0_0v (fun _ => activeSpan129) n5738_0_0t6
private theorem n5738_0_0j7 : SpanFeatureComponent (atomOwner ⟨5738,by decide⟩) 129 (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) (⟨91554959,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5738_0_0v (by simp) n5738_0_0t7
private theorem n5738_0_0j8 : SpanFeatureComponent (atomOwner ⟨5738,by decide⟩) 129 (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) (⟨91554959,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5738_0_0v (by simp) n5738_0_0t8
private theorem n5738_0_0j9 : SpanFeatureComponent (atomOwner ⟨5738,by decide⟩) 129 (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) (⟨91554959,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5738_0_0v (by simp) n5738_0_0t9
private theorem n5738_0_0j4 : SpanFeatureComponent (atomOwner ⟨5738,by decide⟩) 129 (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) (⟨91554959,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5738_valid endpointValue5739_valid endpointPass5738_4
private theorem n5738_0_0j10 : SpanFeatureComponent (atomOwner ⟨5738,by decide⟩) 129 (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) (⟨91554959,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5738_valid endpointValue5739_valid endpointPass5738_10
theorem atomReplay5738 : Numerics.SpanFeatureBounds (atomOwner ⟨5738,by decide⟩) (atomSpan ⟨5738,by decide⟩) (atomLeft ⟨5738,by decide⟩) (atomRight ⟨5738,by decide⟩) := by
  have hs : atomSpan ⟨5738,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5738,by decide⟩ = (⟨29297162069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5738,by decide⟩ = (⟨91554959,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5738_0_0j0
  · exact n5738_0_0j1
  · exact n5738_0_0j2
  · exact n5738_0_0j3
  · exact n5738_0_0j4
  · exact n5738_0_0j5
  · exact n5738_0_0j6
  · exact n5738_0_0j7
  · exact n5738_0_0j8
  · exact n5738_0_0j9
  · exact n5738_0_0j10
private theorem n5739_0_0j0 : SpanFeatureComponent (atomOwner ⟨5739,by decide⟩) 129 (⟨91554959,141557760,by decide,by decide⟩ : ℚ) (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5739_0_0v (by simp) n5739_0_0t0
private theorem n5739_0_0j1 : SpanFeatureComponent (atomOwner ⟨5739,by decide⟩) 129 (⟨91554959,141557760,by decide,by decide⟩ : ℚ) (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5739_0_0v (by simp) n5739_0_0t1
private theorem n5739_0_0j2 : SpanFeatureComponent (atomOwner ⟨5739,by decide⟩) 129 (⟨91554959,141557760,by decide,by decide⟩ : ℚ) (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5739_0_0v (by simp) n5739_0_0t2
private theorem n5739_0_0j3 : SpanFeatureComponent (atomOwner ⟨5739,by decide⟩) 129 (⟨91554959,141557760,by decide,by decide⟩ : ℚ) (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5739_0_0v (by simp) n5739_0_0t3
private theorem n5739_0_0j5 : SpanFeatureComponent (atomOwner ⟨5739,by decide⟩) 129 (⟨91554959,141557760,by decide,by decide⟩ : ℚ) (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5739_0_0v (by simp) n5739_0_0t5
private theorem n5739_0_0j6 : SpanFeatureComponent (atomOwner ⟨5739,by decide⟩) 129 (⟨91554959,141557760,by decide,by decide⟩ : ℚ) (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5739_0_0v (fun _ => activeSpan129) n5739_0_0t6
private theorem n5739_0_0j7 : SpanFeatureComponent (atomOwner ⟨5739,by decide⟩) 129 (⟨91554959,141557760,by decide,by decide⟩ : ℚ) (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5739_0_0v (by simp) n5739_0_0t7
private theorem n5739_0_0j8 : SpanFeatureComponent (atomOwner ⟨5739,by decide⟩) 129 (⟨91554959,141557760,by decide,by decide⟩ : ℚ) (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5739_0_0v (by simp) n5739_0_0t8
private theorem n5739_0_0j9 : SpanFeatureComponent (atomOwner ⟨5739,by decide⟩) 129 (⟨91554959,141557760,by decide,by decide⟩ : ℚ) (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5739_0_0v (by simp) n5739_0_0t9
private theorem n5739_0_0j4 : SpanFeatureComponent (atomOwner ⟨5739,by decide⟩) 129 (⟨91554959,141557760,by decide,by decide⟩ : ℚ) (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5739_valid endpointValue5740_valid endpointPass5739_4
private theorem n5739_0_0j10 : SpanFeatureComponent (atomOwner ⟨5739,by decide⟩) 129 (⟨91554959,141557760,by decide,by decide⟩ : ℚ) (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5739_valid endpointValue5740_valid endpointPass5739_10
theorem atomReplay5739 : Numerics.SpanFeatureBounds (atomOwner ⟨5739,by decide⟩) (atomSpan ⟨5739,by decide⟩) (atomLeft ⟨5739,by decide⟩) (atomRight ⟨5739,by decide⟩) := by
  have hs : atomSpan ⟨5739,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5739,by decide⟩ = (⟨91554959,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5739,by decide⟩ = (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5739_0_0j0
  · exact n5739_0_0j1
  · exact n5739_0_0j2
  · exact n5739_0_0j3
  · exact n5739_0_0j4
  · exact n5739_0_0j5
  · exact n5739_0_0j6
  · exact n5739_0_0j7
  · exact n5739_0_0j8
  · exact n5739_0_0j9
  · exact n5739_0_0j10
private theorem n5740_0_0j0 : SpanFeatureComponent (atomOwner ⟨5740,by decide⟩) 129 (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5740_0_0v (by simp) n5740_0_0t0
private theorem n5740_0_0j1 : SpanFeatureComponent (atomOwner ⟨5740,by decide⟩) 129 (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5740_0_0v (by simp) n5740_0_0t1
private theorem n5740_0_0j2 : SpanFeatureComponent (atomOwner ⟨5740,by decide⟩) 129 (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5740_0_0v (by simp) n5740_0_0t2
private theorem n5740_0_0j3 : SpanFeatureComponent (atomOwner ⟨5740,by decide⟩) 129 (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5740_0_0v (by simp) n5740_0_0t3
private theorem n5740_0_0j5 : SpanFeatureComponent (atomOwner ⟨5740,by decide⟩) 129 (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5740_0_0v (by simp) n5740_0_0t5
private theorem n5740_0_0j6 : SpanFeatureComponent (atomOwner ⟨5740,by decide⟩) 129 (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5740_0_0v (fun _ => activeSpan129) n5740_0_0t6
private theorem n5740_0_0j7 : SpanFeatureComponent (atomOwner ⟨5740,by decide⟩) 129 (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5740_0_0v (by simp) n5740_0_0t7
private theorem n5740_0_0j8 : SpanFeatureComponent (atomOwner ⟨5740,by decide⟩) 129 (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5740_0_0v (by simp) n5740_0_0t8
private theorem n5740_0_0j9 : SpanFeatureComponent (atomOwner ⟨5740,by decide⟩) 129 (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5740_0_0v (by simp) n5740_0_0t9
private theorem n5740_0_0j4 : SpanFeatureComponent (atomOwner ⟨5740,by decide⟩) 129 (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5740_valid endpointValue5741_valid endpointPass5740_4
private theorem n5740_0_0j10 : SpanFeatureComponent (atomOwner ⟨5740,by decide⟩) 129 (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5740_valid endpointValue5741_valid endpointPass5740_10
theorem atomReplay5740 : Numerics.SpanFeatureBounds (atomOwner ⟨5740,by decide⟩) (atomSpan ⟨5740,by decide⟩) (atomLeft ⟨5740,by decide⟩) (atomRight ⟨5740,by decide⟩) := by
  have hs : atomSpan ⟨5740,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5740,by decide⟩ = (⟨1085111561,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5740,by decide⟩ = (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5740_0_0j0
  · exact n5740_0_0j1
  · exact n5740_0_0j2
  · exact n5740_0_0j3
  · exact n5740_0_0j4
  · exact n5740_0_0j5
  · exact n5740_0_0j6
  · exact n5740_0_0j7
  · exact n5740_0_0j8
  · exact n5740_0_0j9
  · exact n5740_0_0j10
private theorem n5741_0_0j0 : SpanFeatureComponent (atomOwner ⟨5741,by decide⟩) 129 (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5741_0_0v (by simp) n5741_0_0t0
private theorem n5741_0_0j1 : SpanFeatureComponent (atomOwner ⟨5741,by decide⟩) 129 (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5741_0_0v (by simp) n5741_0_0t1
private theorem n5741_0_0j2 : SpanFeatureComponent (atomOwner ⟨5741,by decide⟩) 129 (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5741_0_0v (by simp) n5741_0_0t2
private theorem n5741_0_0j3 : SpanFeatureComponent (atomOwner ⟨5741,by decide⟩) 129 (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5741_0_0v (by simp) n5741_0_0t3
private theorem n5741_0_0j5 : SpanFeatureComponent (atomOwner ⟨5741,by decide⟩) 129 (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5741_0_0v (by simp) n5741_0_0t5
private theorem n5741_0_0j6 : SpanFeatureComponent (atomOwner ⟨5741,by decide⟩) 129 (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5741_0_0v (fun _ => activeSpan129) n5741_0_0t6
private theorem n5741_0_0j7 : SpanFeatureComponent (atomOwner ⟨5741,by decide⟩) 129 (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5741_0_0v (by simp) n5741_0_0t7
private theorem n5741_0_0j8 : SpanFeatureComponent (atomOwner ⟨5741,by decide⟩) 129 (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5741_0_0v (by simp) n5741_0_0t8
private theorem n5741_0_0j9 : SpanFeatureComponent (atomOwner ⟨5741,by decide⟩) 129 (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5741_0_0v (by simp) n5741_0_0t9
private theorem n5741_0_0j4 : SpanFeatureComponent (atomOwner ⟨5741,by decide⟩) 129 (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5741_valid endpointValue5742_valid endpointPass5741_4
private theorem n5741_0_0j10 : SpanFeatureComponent (atomOwner ⟨5741,by decide⟩) 129 (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5741_valid endpointValue5742_valid endpointPass5741_10
theorem atomReplay5741 : Numerics.SpanFeatureBounds (atomOwner ⟨5741,by decide⟩) (atomSpan ⟨5741,by decide⟩) (atomLeft ⟨5741,by decide⟩) (atomRight ⟨5741,by decide⟩) := by
  have hs : atomSpan ⟨5741,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5741,by decide⟩ = (⟨3662304733,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5741,by decide⟩ = (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5741_0_0j0
  · exact n5741_0_0j1
  · exact n5741_0_0j2
  · exact n5741_0_0j3
  · exact n5741_0_0j4
  · exact n5741_0_0j5
  · exact n5741_0_0j6
  · exact n5741_0_0j7
  · exact n5741_0_0j8
  · exact n5741_0_0j9
  · exact n5741_0_0j10
private theorem n5742_0_0j0 : SpanFeatureComponent (atomOwner ⟨5742,by decide⟩) 129 (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) (⟨2119451,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5742_0_0v (by simp) n5742_0_0t0
private theorem n5742_0_0j1 : SpanFeatureComponent (atomOwner ⟨5742,by decide⟩) 129 (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) (⟨2119451,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5742_0_0v (by simp) n5742_0_0t1
private theorem n5742_0_0j2 : SpanFeatureComponent (atomOwner ⟨5742,by decide⟩) 129 (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) (⟨2119451,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5742_0_0v (by simp) n5742_0_0t2
private theorem n5742_0_0j3 : SpanFeatureComponent (atomOwner ⟨5742,by decide⟩) 129 (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) (⟨2119451,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5742_0_0v (by simp) n5742_0_0t3
private theorem n5742_0_0j5 : SpanFeatureComponent (atomOwner ⟨5742,by decide⟩) 129 (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) (⟨2119451,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5742_0_0v (by simp) n5742_0_0t5
private theorem n5742_0_0j6 : SpanFeatureComponent (atomOwner ⟨5742,by decide⟩) 129 (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) (⟨2119451,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5742_0_0v (fun _ => activeSpan129) n5742_0_0t6
private theorem n5742_0_0j7 : SpanFeatureComponent (atomOwner ⟨5742,by decide⟩) 129 (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) (⟨2119451,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5742_0_0v (by simp) n5742_0_0t7
private theorem n5742_0_0j8 : SpanFeatureComponent (atomOwner ⟨5742,by decide⟩) 129 (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) (⟨2119451,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5742_0_0v (by simp) n5742_0_0t8
private theorem n5742_0_0j9 : SpanFeatureComponent (atomOwner ⟨5742,by decide⟩) 129 (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) (⟨2119451,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5742_0_0v (by simp) n5742_0_0t9
private theorem n5742_0_0j4 : SpanFeatureComponent (atomOwner ⟨5742,by decide⟩) 129 (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) (⟨2119451,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5742_valid endpointValue5743_valid endpointPass5742_4
private theorem n5742_0_0j10 : SpanFeatureComponent (atomOwner ⟨5742,by decide⟩) 129 (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) (⟨2119451,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5742_valid endpointValue5743_valid endpointPass5742_10
theorem atomReplay5742 : Numerics.SpanFeatureBounds (atomOwner ⟨5742,by decide⟩) (atomSpan ⟨5742,by decide⟩) (atomLeft ⟨5742,by decide⟩) (atomRight ⟨5742,by decide⟩) := by
  have hs : atomSpan ⟨5742,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5742,by decide⟩ = (⟨1171954561,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5742,by decide⟩ = (⟨2119451,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5742_0_0j0
  · exact n5742_0_0j1
  · exact n5742_0_0j2
  · exact n5742_0_0j3
  · exact n5742_0_0j4
  · exact n5742_0_0j5
  · exact n5742_0_0j6
  · exact n5742_0_0j7
  · exact n5742_0_0j8
  · exact n5742_0_0j9
  · exact n5742_0_0j10
private theorem n5743_0_0j0 : SpanFeatureComponent (atomOwner ⟨5743,by decide⟩) 129 (⟨2119451,3276800,by decide,by decide⟩ : ℚ) (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5743_0_0v (by simp) n5743_0_0t0
private theorem n5743_0_0j1 : SpanFeatureComponent (atomOwner ⟨5743,by decide⟩) 129 (⟨2119451,3276800,by decide,by decide⟩ : ℚ) (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5743_0_0v (by simp) n5743_0_0t1
private theorem n5743_0_0j2 : SpanFeatureComponent (atomOwner ⟨5743,by decide⟩) 129 (⟨2119451,3276800,by decide,by decide⟩ : ℚ) (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5743_0_0v (by simp) n5743_0_0t2
private theorem n5743_0_0j3 : SpanFeatureComponent (atomOwner ⟨5743,by decide⟩) 129 (⟨2119451,3276800,by decide,by decide⟩ : ℚ) (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5743_0_0v (by simp) n5743_0_0t3
private theorem n5743_0_0j5 : SpanFeatureComponent (atomOwner ⟨5743,by decide⟩) 129 (⟨2119451,3276800,by decide,by decide⟩ : ℚ) (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5743_0_0v (by simp) n5743_0_0t5
private theorem n5743_0_0j6 : SpanFeatureComponent (atomOwner ⟨5743,by decide⟩) 129 (⟨2119451,3276800,by decide,by decide⟩ : ℚ) (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5743_0_0v (fun _ => activeSpan129) n5743_0_0t6
private theorem n5743_0_0j7 : SpanFeatureComponent (atomOwner ⟨5743,by decide⟩) 129 (⟨2119451,3276800,by decide,by decide⟩ : ℚ) (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5743_0_0v (by simp) n5743_0_0t7
private theorem n5743_0_0j8 : SpanFeatureComponent (atomOwner ⟨5743,by decide⟩) 129 (⟨2119451,3276800,by decide,by decide⟩ : ℚ) (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5743_0_0v (by simp) n5743_0_0t8
private theorem n5743_0_0j9 : SpanFeatureComponent (atomOwner ⟨5743,by decide⟩) 129 (⟨2119451,3276800,by decide,by decide⟩ : ℚ) (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5743_0_0v (by simp) n5743_0_0t9
private theorem n5743_0_0j4 : SpanFeatureComponent (atomOwner ⟨5743,by decide⟩) 129 (⟨2119451,3276800,by decide,by decide⟩ : ℚ) (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5743_valid endpointValue5744_valid endpointPass5743_4
private theorem n5743_0_0j10 : SpanFeatureComponent (atomOwner ⟨5743,by decide⟩) 129 (⟨2119451,3276800,by decide,by decide⟩ : ℚ) (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5743_valid endpointValue5744_valid endpointPass5743_10
theorem atomReplay5743 : Numerics.SpanFeatureBounds (atomOwner ⟨5743,by decide⟩) (atomSpan ⟨5743,by decide⟩) (atomLeft ⟨5743,by decide⟩) (atomRight ⟨5743,by decide⟩) := by
  have hs : atomSpan ⟨5743,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5743,by decide⟩ = (⟨2119451,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5743,by decide⟩ = (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5743_0_0j0
  · exact n5743_0_0j1
  · exact n5743_0_0j2
  · exact n5743_0_0j3
  · exact n5743_0_0j4
  · exact n5743_0_0j5
  · exact n5743_0_0j6
  · exact n5743_0_0j7
  · exact n5743_0_0j8
  · exact n5743_0_0j9
  · exact n5743_0_0j10
private theorem n5744_0_0j0 : SpanFeatureComponent (atomOwner ⟨5744,by decide⟩) 129 (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5744_0_0v (by simp) n5744_0_0t0
private theorem n5744_0_0j1 : SpanFeatureComponent (atomOwner ⟨5744,by decide⟩) 129 (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5744_0_0v (by simp) n5744_0_0t1
private theorem n5744_0_0j2 : SpanFeatureComponent (atomOwner ⟨5744,by decide⟩) 129 (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5744_0_0v (by simp) n5744_0_0t2
private theorem n5744_0_0j3 : SpanFeatureComponent (atomOwner ⟨5744,by decide⟩) 129 (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5744_0_0v (by simp) n5744_0_0t3
private theorem n5744_0_0j5 : SpanFeatureComponent (atomOwner ⟨5744,by decide⟩) 129 (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5744_0_0v (by simp) n5744_0_0t5
private theorem n5744_0_0j6 : SpanFeatureComponent (atomOwner ⟨5744,by decide⟩) 129 (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5744_0_0v (fun _ => activeSpan129) n5744_0_0t6
private theorem n5744_0_0j7 : SpanFeatureComponent (atomOwner ⟨5744,by decide⟩) 129 (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5744_0_0v (by simp) n5744_0_0t7
private theorem n5744_0_0j8 : SpanFeatureComponent (atomOwner ⟨5744,by decide⟩) 129 (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5744_0_0v (by simp) n5744_0_0t8
private theorem n5744_0_0j9 : SpanFeatureComponent (atomOwner ⟨5744,by decide⟩) 129 (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5744_0_0v (by simp) n5744_0_0t9
private theorem n5744_0_0j4 : SpanFeatureComponent (atomOwner ⟨5744,by decide⟩) 129 (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5744_valid endpointValue5745_valid endpointPass5744_4
private theorem n5744_0_0j10 : SpanFeatureComponent (atomOwner ⟨5744,by decide⟩) 129 (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5744_valid endpointValue5745_valid endpointPass5744_10
theorem atomReplay5744 : Numerics.SpanFeatureBounds (atomOwner ⟨5744,by decide⟩) (atomSpan ⟨5744,by decide⟩) (atomLeft ⟨5744,by decide⟩) (atomRight ⟨5744,by decide⟩) := by
  have hs : atomSpan ⟨5744,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5744,by decide⟩ = (⟨5859943531,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5744,by decide⟩ = (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5744_0_0j0
  · exact n5744_0_0j1
  · exact n5744_0_0j2
  · exact n5744_0_0j3
  · exact n5744_0_0j4
  · exact n5744_0_0j5
  · exact n5744_0_0j6
  · exact n5744_0_0j7
  · exact n5744_0_0j8
  · exact n5744_0_0j9
  · exact n5744_0_0j10
private theorem n5745_0_0j0 : SpanFeatureComponent (atomOwner ⟨5745,by decide⟩) 129 (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5745_0_0v (by simp) n5745_0_0t0
private theorem n5745_0_0j1 : SpanFeatureComponent (atomOwner ⟨5745,by decide⟩) 129 (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5745_0_0v (by simp) n5745_0_0t1
private theorem n5745_0_0j2 : SpanFeatureComponent (atomOwner ⟨5745,by decide⟩) 129 (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5745_0_0v (by simp) n5745_0_0t2
private theorem n5745_0_0j3 : SpanFeatureComponent (atomOwner ⟨5745,by decide⟩) 129 (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5745_0_0v (by simp) n5745_0_0t3
private theorem n5745_0_0j5 : SpanFeatureComponent (atomOwner ⟨5745,by decide⟩) 129 (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5745_0_0v (by simp) n5745_0_0t5
private theorem n5745_0_0j6 : SpanFeatureComponent (atomOwner ⟨5745,by decide⟩) 129 (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5745_0_0v (fun _ => activeSpan129) n5745_0_0t6
private theorem n5745_0_0j7 : SpanFeatureComponent (atomOwner ⟨5745,by decide⟩) 129 (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5745_0_0v (by simp) n5745_0_0t7
private theorem n5745_0_0j8 : SpanFeatureComponent (atomOwner ⟨5745,by decide⟩) 129 (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5745_0_0v (by simp) n5745_0_0t8
private theorem n5745_0_0j9 : SpanFeatureComponent (atomOwner ⟨5745,by decide⟩) 129 (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5745_0_0v (by simp) n5745_0_0t9
private theorem n5745_0_0j4 : SpanFeatureComponent (atomOwner ⟨5745,by decide⟩) 129 (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5745_valid endpointValue5746_valid endpointPass5745_4
private theorem n5745_0_0j10 : SpanFeatureComponent (atomOwner ⟨5745,by decide⟩) 129 (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5745_valid endpointValue5746_valid endpointPass5745_10
theorem atomReplay5745 : Numerics.SpanFeatureBounds (atomOwner ⟨5745,by decide⟩) (atomSpan ⟨5745,by decide⟩) (atomLeft ⟨5745,by decide⟩) (atomRight ⟨5745,by decide⟩) := by
  have hs : atomSpan ⟨5745,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5745,by decide⟩ = (⟨3662518139,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5745,by decide⟩ = (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5745_0_0j0
  · exact n5745_0_0j1
  · exact n5745_0_0j2
  · exact n5745_0_0j3
  · exact n5745_0_0j4
  · exact n5745_0_0j5
  · exact n5745_0_0j6
  · exact n5745_0_0j7
  · exact n5745_0_0j8
  · exact n5745_0_0j9
  · exact n5745_0_0j10
private theorem n5746_0_0j0 : SpanFeatureComponent (atomOwner ⟨5746,by decide⟩) 129 (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) (⟨91565629,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5746_0_0v (by simp) n5746_0_0t0
private theorem n5746_0_0j1 : SpanFeatureComponent (atomOwner ⟨5746,by decide⟩) 129 (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) (⟨91565629,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5746_0_0v (by simp) n5746_0_0t1
private theorem n5746_0_0j2 : SpanFeatureComponent (atomOwner ⟨5746,by decide⟩) 129 (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) (⟨91565629,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5746_0_0v (by simp) n5746_0_0t2
private theorem n5746_0_0j3 : SpanFeatureComponent (atomOwner ⟨5746,by decide⟩) 129 (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) (⟨91565629,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5746_0_0v (by simp) n5746_0_0t3
private theorem n5746_0_0j5 : SpanFeatureComponent (atomOwner ⟨5746,by decide⟩) 129 (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) (⟨91565629,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5746_0_0v (by simp) n5746_0_0t5
private theorem n5746_0_0j6 : SpanFeatureComponent (atomOwner ⟨5746,by decide⟩) 129 (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) (⟨91565629,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5746_0_0v (fun _ => activeSpan129) n5746_0_0t6
private theorem n5746_0_0j7 : SpanFeatureComponent (atomOwner ⟨5746,by decide⟩) 129 (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) (⟨91565629,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5746_0_0v (by simp) n5746_0_0t7
private theorem n5746_0_0j8 : SpanFeatureComponent (atomOwner ⟨5746,by decide⟩) 129 (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) (⟨91565629,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5746_0_0v (by simp) n5746_0_0t8
private theorem n5746_0_0j9 : SpanFeatureComponent (atomOwner ⟨5746,by decide⟩) 129 (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) (⟨91565629,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5746_0_0v (by simp) n5746_0_0t9
private theorem n5746_0_0j4 : SpanFeatureComponent (atomOwner ⟨5746,by decide⟩) 129 (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) (⟨91565629,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5746_valid endpointValue5747_valid endpointPass5746_4
private theorem n5746_0_0j10 : SpanFeatureComponent (atomOwner ⟨5746,by decide⟩) 129 (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) (⟨91565629,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5746_valid endpointValue5747_valid endpointPass5746_10
theorem atomReplay5746 : Numerics.SpanFeatureBounds (atomOwner ⟨5746,by decide⟩) (atomSpan ⟨5746,by decide⟩) (atomLeft ⟨5746,by decide⟩) (atomRight ⟨5746,by decide⟩) := by
  have hs : atomSpan ⟨5746,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5746,by decide⟩ = (⟨1085206407,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5746,by decide⟩ = (⟨91565629,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5746_0_0j0
  · exact n5746_0_0j1
  · exact n5746_0_0j2
  · exact n5746_0_0j3
  · exact n5746_0_0j4
  · exact n5746_0_0j5
  · exact n5746_0_0j6
  · exact n5746_0_0j7
  · exact n5746_0_0j8
  · exact n5746_0_0j9
  · exact n5746_0_0j10
private theorem n5747_0_0j0 : SpanFeatureComponent (atomOwner ⟨5747,by decide⟩) 129 (⟨91565629,141557760,by decide,by decide⟩ : ℚ) (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5747_0_0v (by simp) n5747_0_0t0
private theorem n5747_0_0j1 : SpanFeatureComponent (atomOwner ⟨5747,by decide⟩) 129 (⟨91565629,141557760,by decide,by decide⟩ : ℚ) (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5747_0_0v (by simp) n5747_0_0t1
private theorem n5747_0_0j2 : SpanFeatureComponent (atomOwner ⟨5747,by decide⟩) 129 (⟨91565629,141557760,by decide,by decide⟩ : ℚ) (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5747_0_0v (by simp) n5747_0_0t2
private theorem n5747_0_0j3 : SpanFeatureComponent (atomOwner ⟨5747,by decide⟩) 129 (⟨91565629,141557760,by decide,by decide⟩ : ℚ) (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5747_0_0v (by simp) n5747_0_0t3
private theorem n5747_0_0j5 : SpanFeatureComponent (atomOwner ⟨5747,by decide⟩) 129 (⟨91565629,141557760,by decide,by decide⟩ : ℚ) (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5747_0_0v (by simp) n5747_0_0t5
private theorem n5747_0_0j6 : SpanFeatureComponent (atomOwner ⟨5747,by decide⟩) 129 (⟨91565629,141557760,by decide,by decide⟩ : ℚ) (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5747_0_0v (fun _ => activeSpan129) n5747_0_0t6
private theorem n5747_0_0j7 : SpanFeatureComponent (atomOwner ⟨5747,by decide⟩) 129 (⟨91565629,141557760,by decide,by decide⟩ : ℚ) (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5747_0_0v (by simp) n5747_0_0t7
private theorem n5747_0_0j8 : SpanFeatureComponent (atomOwner ⟨5747,by decide⟩) 129 (⟨91565629,141557760,by decide,by decide⟩ : ℚ) (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5747_0_0v (by simp) n5747_0_0t8
private theorem n5747_0_0j9 : SpanFeatureComponent (atomOwner ⟨5747,by decide⟩) 129 (⟨91565629,141557760,by decide,by decide⟩ : ℚ) (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5747_0_0v (by simp) n5747_0_0t9
private theorem n5747_0_0j4 : SpanFeatureComponent (atomOwner ⟨5747,by decide⟩) 129 (⟨91565629,141557760,by decide,by decide⟩ : ℚ) (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5747_valid endpointValue5748_valid endpointPass5747_4
private theorem n5747_0_0j10 : SpanFeatureComponent (atomOwner ⟨5747,by decide⟩) 129 (⟨91565629,141557760,by decide,by decide⟩ : ℚ) (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5747_valid endpointValue5748_valid endpointPass5747_10
theorem atomReplay5747 : Numerics.SpanFeatureBounds (atomOwner ⟨5747,by decide⟩) (atomSpan ⟨5747,by decide⟩) (atomLeft ⟨5747,by decide⟩) (atomRight ⟨5747,by decide⟩) := by
  have hs : atomSpan ⟨5747,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5747,by decide⟩ = (⟨91565629,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5747,by decide⟩ = (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5747_0_0j0
  · exact n5747_0_0j1
  · exact n5747_0_0j2
  · exact n5747_0_0j3
  · exact n5747_0_0j4
  · exact n5747_0_0j5
  · exact n5747_0_0j6
  · exact n5747_0_0j7
  · exact n5747_0_0j8
  · exact n5747_0_0j9
  · exact n5747_0_0j10
private theorem n5748_0_0j0 : SpanFeatureComponent (atomOwner ⟨5748,by decide⟩) 129 (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) (⟨27131351,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5748_0_0v (by simp) n5748_0_0t0
private theorem n5748_0_0j1 : SpanFeatureComponent (atomOwner ⟨5748,by decide⟩) 129 (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) (⟨27131351,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5748_0_0v (by simp) n5748_0_0t1
private theorem n5748_0_0j2 : SpanFeatureComponent (atomOwner ⟨5748,by decide⟩) 129 (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) (⟨27131351,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5748_0_0v (by simp) n5748_0_0t2
private theorem n5748_0_0j3 : SpanFeatureComponent (atomOwner ⟨5748,by decide⟩) 129 (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) (⟨27131351,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5748_0_0v (by simp) n5748_0_0t3
private theorem n5748_0_0j5 : SpanFeatureComponent (atomOwner ⟨5748,by decide⟩) 129 (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) (⟨27131351,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5748_0_0v (by simp) n5748_0_0t5
private theorem n5748_0_0j6 : SpanFeatureComponent (atomOwner ⟨5748,by decide⟩) 129 (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) (⟨27131351,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5748_0_0v (fun _ => activeSpan129) n5748_0_0t6
private theorem n5748_0_0j7 : SpanFeatureComponent (atomOwner ⟨5748,by decide⟩) 129 (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) (⟨27131351,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5748_0_0v (by simp) n5748_0_0t7
private theorem n5748_0_0j8 : SpanFeatureComponent (atomOwner ⟨5748,by decide⟩) 129 (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) (⟨27131351,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5748_0_0v (by simp) n5748_0_0t8
private theorem n5748_0_0j9 : SpanFeatureComponent (atomOwner ⟨5748,by decide⟩) 129 (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) (⟨27131351,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5748_0_0v (by simp) n5748_0_0t9
private theorem n5748_0_0j4 : SpanFeatureComponent (atomOwner ⟨5748,by decide⟩) 129 (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) (⟨27131351,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5748_valid endpointValue5749_valid endpointPass5748_4
private theorem n5748_0_0j10 : SpanFeatureComponent (atomOwner ⟨5748,by decide⟩) 129 (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) (⟨27131351,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5748_valid endpointValue5749_valid endpointPass5748_10
theorem atomReplay5748 : Numerics.SpanFeatureBounds (atomOwner ⟨5748,by decide⟩) (atomSpan ⟨5748,by decide⟩) (atomLeft ⟨5748,by decide⟩) (atomRight ⟨5748,by decide⟩) := by
  have hs : atomSpan ⟨5748,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5748,by decide⟩ = (⟨29301429979,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5748,by decide⟩ = (⟨27131351,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5748_0_0j0
  · exact n5748_0_0j1
  · exact n5748_0_0j2
  · exact n5748_0_0j3
  · exact n5748_0_0j4
  · exact n5748_0_0j5
  · exact n5748_0_0j6
  · exact n5748_0_0j7
  · exact n5748_0_0j8
  · exact n5748_0_0j9
  · exact n5748_0_0j10
private theorem n5749_0_0j0 : SpanFeatureComponent (atomOwner ⟨5749,by decide⟩) 129 (⟨27131351,41943040,by decide,by decide⟩ : ℚ) (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5749_0_0v (by simp) n5749_0_0t0
private theorem n5749_0_0j1 : SpanFeatureComponent (atomOwner ⟨5749,by decide⟩) 129 (⟨27131351,41943040,by decide,by decide⟩ : ℚ) (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5749_0_0v (by simp) n5749_0_0t1
private theorem n5749_0_0j2 : SpanFeatureComponent (atomOwner ⟨5749,by decide⟩) 129 (⟨27131351,41943040,by decide,by decide⟩ : ℚ) (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5749_0_0v (by simp) n5749_0_0t2
private theorem n5749_0_0j3 : SpanFeatureComponent (atomOwner ⟨5749,by decide⟩) 129 (⟨27131351,41943040,by decide,by decide⟩ : ℚ) (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5749_0_0v (by simp) n5749_0_0t3
private theorem n5749_0_0j5 : SpanFeatureComponent (atomOwner ⟨5749,by decide⟩) 129 (⟨27131351,41943040,by decide,by decide⟩ : ℚ) (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5749_0_0v (by simp) n5749_0_0t5
private theorem n5749_0_0j6 : SpanFeatureComponent (atomOwner ⟨5749,by decide⟩) 129 (⟨27131351,41943040,by decide,by decide⟩ : ℚ) (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5749_0_0v (fun _ => activeSpan129) n5749_0_0t6
private theorem n5749_0_0j7 : SpanFeatureComponent (atomOwner ⟨5749,by decide⟩) 129 (⟨27131351,41943040,by decide,by decide⟩ : ℚ) (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5749_0_0v (by simp) n5749_0_0t7
private theorem n5749_0_0j8 : SpanFeatureComponent (atomOwner ⟨5749,by decide⟩) 129 (⟨27131351,41943040,by decide,by decide⟩ : ℚ) (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5749_0_0v (by simp) n5749_0_0t8
private theorem n5749_0_0j9 : SpanFeatureComponent (atomOwner ⟨5749,by decide⟩) 129 (⟨27131351,41943040,by decide,by decide⟩ : ℚ) (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5749_0_0v (by simp) n5749_0_0t9
private theorem n5749_0_0j4 : SpanFeatureComponent (atomOwner ⟨5749,by decide⟩) 129 (⟨27131351,41943040,by decide,by decide⟩ : ℚ) (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5749_valid endpointValue5750_valid endpointPass5749_4
private theorem n5749_0_0j10 : SpanFeatureComponent (atomOwner ⟨5749,by decide⟩) 129 (⟨27131351,41943040,by decide,by decide⟩ : ℚ) (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5749_valid endpointValue5750_valid endpointPass5749_10
theorem atomReplay5749 : Numerics.SpanFeatureBounds (atomOwner ⟨5749,by decide⟩) (atomSpan ⟨5749,by decide⟩) (atomLeft ⟨5749,by decide⟩) (atomRight ⟨5749,by decide⟩) := by
  have hs : atomSpan ⟨5749,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5749,by decide⟩ = (⟨27131351,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5749,by decide⟩ = (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5749_0_0j0
  · exact n5749_0_0j1
  · exact n5749_0_0j2
  · exact n5749_0_0j3
  · exact n5749_0_0j4
  · exact n5749_0_0j5
  · exact n5749_0_0j6
  · exact n5749_0_0j7
  · exact n5749_0_0j8
  · exact n5749_0_0j9
  · exact n5749_0_0j10
private theorem n5750_0_0j0 : SpanFeatureComponent (atomOwner ⟨5750,by decide⟩) 129 (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) (⟨111781,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5750_0_0v (by simp) n5750_0_0t0
private theorem n5750_0_0j1 : SpanFeatureComponent (atomOwner ⟨5750,by decide⟩) 129 (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) (⟨111781,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5750_0_0v (by simp) n5750_0_0t1
private theorem n5750_0_0j2 : SpanFeatureComponent (atomOwner ⟨5750,by decide⟩) 129 (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) (⟨111781,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5750_0_0v (by simp) n5750_0_0t2
private theorem n5750_0_0j3 : SpanFeatureComponent (atomOwner ⟨5750,by decide⟩) 129 (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) (⟨111781,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5750_0_0v (by simp) n5750_0_0t3
private theorem n5750_0_0j5 : SpanFeatureComponent (atomOwner ⟨5750,by decide⟩) 129 (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) (⟨111781,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5750_0_0v (by simp) n5750_0_0t5
private theorem n5750_0_0j6 : SpanFeatureComponent (atomOwner ⟨5750,by decide⟩) 129 (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) (⟨111781,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5750_0_0v (fun _ => activeSpan129) n5750_0_0t6
private theorem n5750_0_0j7 : SpanFeatureComponent (atomOwner ⟨5750,by decide⟩) 129 (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) (⟨111781,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5750_0_0v (by simp) n5750_0_0t7
private theorem n5750_0_0j8 : SpanFeatureComponent (atomOwner ⟨5750,by decide⟩) 129 (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) (⟨111781,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5750_0_0v (by simp) n5750_0_0t8
private theorem n5750_0_0j9 : SpanFeatureComponent (atomOwner ⟨5750,by decide⟩) 129 (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) (⟨111781,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5750_0_0v (by simp) n5750_0_0t9
private theorem n5750_0_0j4 : SpanFeatureComponent (atomOwner ⟨5750,by decide⟩) 129 (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) (⟨111781,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5750_valid endpointValue5751_valid endpointPass5750_4
private theorem n5750_0_0j10 : SpanFeatureComponent (atomOwner ⟨5750,by decide⟩) 129 (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) (⟨111781,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5750_valid endpointValue5751_valid endpointPass5750_10
theorem atomReplay5750 : Numerics.SpanFeatureBounds (atomOwner ⟨5750,by decide⟩) (atomSpan ⟨5750,by decide⟩) (atomLeft ⟨5750,by decide⟩) (atomRight ⟨5750,by decide⟩) := by
  have hs : atomSpan ⟨5750,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5750,by decide⟩ = (⟨29302288577,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5750,by decide⟩ = (⟨111781,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5750_0_0j0
  · exact n5750_0_0j1
  · exact n5750_0_0j2
  · exact n5750_0_0j3
  · exact n5750_0_0j4
  · exact n5750_0_0j5
  · exact n5750_0_0j6
  · exact n5750_0_0j7
  · exact n5750_0_0j8
  · exact n5750_0_0j9
  · exact n5750_0_0j10
private theorem n5751_0_0j0 : SpanFeatureComponent (atomOwner ⟨5751,by decide⟩) 129 (⟨111781,172800,by decide,by decide⟩ : ℚ) (⟨217060361,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5751_0_0v (by simp) n5751_0_0t0
private theorem n5751_0_0j1 : SpanFeatureComponent (atomOwner ⟨5751,by decide⟩) 129 (⟨111781,172800,by decide,by decide⟩ : ℚ) (⟨217060361,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5751_0_0v (by simp) n5751_0_0t1
private theorem n5751_0_0j2 : SpanFeatureComponent (atomOwner ⟨5751,by decide⟩) 129 (⟨111781,172800,by decide,by decide⟩ : ℚ) (⟨217060361,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5751_0_0v (by simp) n5751_0_0t2
private theorem n5751_0_0j3 : SpanFeatureComponent (atomOwner ⟨5751,by decide⟩) 129 (⟨111781,172800,by decide,by decide⟩ : ℚ) (⟨217060361,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5751_0_0v (by simp) n5751_0_0t3
private theorem n5751_0_0j5 : SpanFeatureComponent (atomOwner ⟨5751,by decide⟩) 129 (⟨111781,172800,by decide,by decide⟩ : ℚ) (⟨217060361,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5751_0_0v (by simp) n5751_0_0t5
private theorem n5751_0_0j6 : SpanFeatureComponent (atomOwner ⟨5751,by decide⟩) 129 (⟨111781,172800,by decide,by decide⟩ : ℚ) (⟨217060361,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5751_0_0v (fun _ => activeSpan129) n5751_0_0t6
private theorem n5751_0_0j7 : SpanFeatureComponent (atomOwner ⟨5751,by decide⟩) 129 (⟨111781,172800,by decide,by decide⟩ : ℚ) (⟨217060361,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5751_0_0v (by simp) n5751_0_0t7
private theorem n5751_0_0j8 : SpanFeatureComponent (atomOwner ⟨5751,by decide⟩) 129 (⟨111781,172800,by decide,by decide⟩ : ℚ) (⟨217060361,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5751_0_0v (by simp) n5751_0_0t8
private theorem n5751_0_0j9 : SpanFeatureComponent (atomOwner ⟨5751,by decide⟩) 129 (⟨111781,172800,by decide,by decide⟩ : ℚ) (⟨217060361,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5751_0_0v (by simp) n5751_0_0t9
private theorem n5751_0_0j4 : SpanFeatureComponent (atomOwner ⟨5751,by decide⟩) 129 (⟨111781,172800,by decide,by decide⟩ : ℚ) (⟨217060361,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5751_valid endpointValue5752_valid endpointPass5751_4
private theorem n5751_0_0j10 : SpanFeatureComponent (atomOwner ⟨5751,by decide⟩) 129 (⟨111781,172800,by decide,by decide⟩ : ℚ) (⟨217060361,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5751_valid endpointValue5752_valid endpointPass5751_10
theorem atomReplay5751 : Numerics.SpanFeatureBounds (atomOwner ⟨5751,by decide⟩) (atomSpan ⟨5751,by decide⟩) (atomLeft ⟨5751,by decide⟩) (atomRight ⟨5751,by decide⟩) := by
  have hs : atomSpan ⟨5751,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5751,by decide⟩ = (⟨111781,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5751,by decide⟩ = (⟨217060361,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5751_0_0j0
  · exact n5751_0_0j1
  · exact n5751_0_0j2
  · exact n5751_0_0j3
  · exact n5751_0_0j4
  · exact n5751_0_0j5
  · exact n5751_0_0j6
  · exact n5751_0_0j7
  · exact n5751_0_0j8
  · exact n5751_0_0j9
  · exact n5751_0_0j10
private theorem n5752_0_0j0 : SpanFeatureComponent (atomOwner ⟨5752,by decide⟩) 129 (⟨217060361,335544320,by decide,by decide⟩ : ℚ) (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5752_0_0v (by simp) n5752_0_0t0
private theorem n5752_0_0j1 : SpanFeatureComponent (atomOwner ⟨5752,by decide⟩) 129 (⟨217060361,335544320,by decide,by decide⟩ : ℚ) (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5752_0_0v (by simp) n5752_0_0t1
private theorem n5752_0_0j2 : SpanFeatureComponent (atomOwner ⟨5752,by decide⟩) 129 (⟨217060361,335544320,by decide,by decide⟩ : ℚ) (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5752_0_0v (by simp) n5752_0_0t2
private theorem n5752_0_0j3 : SpanFeatureComponent (atomOwner ⟨5752,by decide⟩) 129 (⟨217060361,335544320,by decide,by decide⟩ : ℚ) (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5752_0_0v (by simp) n5752_0_0t3
private theorem n5752_0_0j5 : SpanFeatureComponent (atomOwner ⟨5752,by decide⟩) 129 (⟨217060361,335544320,by decide,by decide⟩ : ℚ) (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5752_0_0v (by simp) n5752_0_0t5
private theorem n5752_0_0j6 : SpanFeatureComponent (atomOwner ⟨5752,by decide⟩) 129 (⟨217060361,335544320,by decide,by decide⟩ : ℚ) (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5752_0_0v (fun _ => activeSpan129) n5752_0_0t6
private theorem n5752_0_0j7 : SpanFeatureComponent (atomOwner ⟨5752,by decide⟩) 129 (⟨217060361,335544320,by decide,by decide⟩ : ℚ) (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5752_0_0v (by simp) n5752_0_0t7
private theorem n5752_0_0j8 : SpanFeatureComponent (atomOwner ⟨5752,by decide⟩) 129 (⟨217060361,335544320,by decide,by decide⟩ : ℚ) (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5752_0_0v (by simp) n5752_0_0t8
private theorem n5752_0_0j9 : SpanFeatureComponent (atomOwner ⟨5752,by decide⟩) 129 (⟨217060361,335544320,by decide,by decide⟩ : ℚ) (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5752_0_0v (by simp) n5752_0_0t9
private theorem n5752_0_0j4 : SpanFeatureComponent (atomOwner ⟨5752,by decide⟩) 129 (⟨217060361,335544320,by decide,by decide⟩ : ℚ) (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5752_valid endpointValue5753_valid endpointPass5752_4
private theorem n5752_0_0j10 : SpanFeatureComponent (atomOwner ⟨5752,by decide⟩) 129 (⟨217060361,335544320,by decide,by decide⟩ : ℚ) (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5752_valid endpointValue5753_valid endpointPass5752_10
theorem atomReplay5752 : Numerics.SpanFeatureBounds (atomOwner ⟨5752,by decide⟩) (atomSpan ⟨5752,by decide⟩) (atomLeft ⟨5752,by decide⟩) (atomRight ⟨5752,by decide⟩) := by
  have hs : atomSpan ⟨5752,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5752,by decide⟩ = (⟨217060361,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5752,by decide⟩ = (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5752_0_0j0
  · exact n5752_0_0j1
  · exact n5752_0_0j2
  · exact n5752_0_0j3
  · exact n5752_0_0j4
  · exact n5752_0_0j5
  · exact n5752_0_0j6
  · exact n5752_0_0j7
  · exact n5752_0_0j8
  · exact n5752_0_0j9
  · exact n5752_0_0j10
private theorem n5753_0_0j0 : SpanFeatureComponent (atomOwner ⟨5753,by decide⟩) 129 (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5753_0_0v (by simp) n5753_0_0t0
private theorem n5753_0_0j1 : SpanFeatureComponent (atomOwner ⟨5753,by decide⟩) 129 (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5753_0_0v (by simp) n5753_0_0t1
private theorem n5753_0_0j2 : SpanFeatureComponent (atomOwner ⟨5753,by decide⟩) 129 (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5753_0_0v (by simp) n5753_0_0t2
private theorem n5753_0_0j3 : SpanFeatureComponent (atomOwner ⟨5753,by decide⟩) 129 (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5753_0_0v (by simp) n5753_0_0t3
private theorem n5753_0_0j5 : SpanFeatureComponent (atomOwner ⟨5753,by decide⟩) 129 (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5753_0_0v (by simp) n5753_0_0t5
private theorem n5753_0_0j6 : SpanFeatureComponent (atomOwner ⟨5753,by decide⟩) 129 (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5753_0_0v (fun _ => activeSpan129) n5753_0_0t6
private theorem n5753_0_0j7 : SpanFeatureComponent (atomOwner ⟨5753,by decide⟩) 129 (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5753_0_0v (by simp) n5753_0_0t7
private theorem n5753_0_0j8 : SpanFeatureComponent (atomOwner ⟨5753,by decide⟩) 129 (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5753_0_0v (by simp) n5753_0_0t8
private theorem n5753_0_0j9 : SpanFeatureComponent (atomOwner ⟨5753,by decide⟩) 129 (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5753_0_0v (by simp) n5753_0_0t9
private theorem n5753_0_0j4 : SpanFeatureComponent (atomOwner ⟨5753,by decide⟩) 129 (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5753_valid endpointValue5754_valid endpointPass5753_4
private theorem n5753_0_0j10 : SpanFeatureComponent (atomOwner ⟨5753,by decide⟩) 129 (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5753_valid endpointValue5754_valid endpointPass5753_10
theorem atomReplay5753 : Numerics.SpanFeatureBounds (atomOwner ⟨5753,by decide⟩) (atomSpan ⟨5753,by decide⟩) (atomLeft ⟨5753,by decide⟩) (atomRight ⟨5753,by decide⟩) := by
  have hs : atomSpan ⟨5753,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5753,by decide⟩ = (⟨3662947423,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5753,by decide⟩ = (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5753_0_0j0
  · exact n5753_0_0j1
  · exact n5753_0_0j2
  · exact n5753_0_0j3
  · exact n5753_0_0j4
  · exact n5753_0_0j5
  · exact n5753_0_0j6
  · exact n5753_0_0j7
  · exact n5753_0_0j8
  · exact n5753_0_0j9
  · exact n5753_0_0j10
private theorem n5754_0_0j0 : SpanFeatureComponent (atomOwner ⟨5754,by decide⟩) 129 (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) (⟨16958589,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5754_0_0v (by simp) n5754_0_0t0
private theorem n5754_0_0j1 : SpanFeatureComponent (atomOwner ⟨5754,by decide⟩) 129 (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) (⟨16958589,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5754_0_0v (by simp) n5754_0_0t1
private theorem n5754_0_0j2 : SpanFeatureComponent (atomOwner ⟨5754,by decide⟩) 129 (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) (⟨16958589,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5754_0_0v (by simp) n5754_0_0t2
private theorem n5754_0_0j3 : SpanFeatureComponent (atomOwner ⟨5754,by decide⟩) 129 (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) (⟨16958589,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5754_0_0v (by simp) n5754_0_0t3
private theorem n5754_0_0j5 : SpanFeatureComponent (atomOwner ⟨5754,by decide⟩) 129 (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) (⟨16958589,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5754_0_0v (by simp) n5754_0_0t5
private theorem n5754_0_0j6 : SpanFeatureComponent (atomOwner ⟨5754,by decide⟩) 129 (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) (⟨16958589,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5754_0_0v (fun _ => activeSpan129) n5754_0_0t6
private theorem n5754_0_0j7 : SpanFeatureComponent (atomOwner ⟨5754,by decide⟩) 129 (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) (⟨16958589,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5754_0_0v (by simp) n5754_0_0t7
private theorem n5754_0_0j8 : SpanFeatureComponent (atomOwner ⟨5754,by decide⟩) 129 (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) (⟨16958589,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5754_0_0v (by simp) n5754_0_0t8
private theorem n5754_0_0j9 : SpanFeatureComponent (atomOwner ⟨5754,by decide⟩) 129 (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) (⟨16958589,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5754_0_0v (by simp) n5754_0_0t9
private theorem n5754_0_0j4 : SpanFeatureComponent (atomOwner ⟨5754,by decide⟩) 129 (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) (⟨16958589,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5754_valid endpointValue5755_valid endpointPass5754_4
private theorem n5754_0_0j10 : SpanFeatureComponent (atomOwner ⟨5754,by decide⟩) 129 (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) (⟨16958589,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5754_valid endpointValue5755_valid endpointPass5754_10
theorem atomReplay5754 : Numerics.SpanFeatureBounds (atomOwner ⟨5754,by decide⟩) (atomSpan ⟨5754,by decide⟩) (atomLeft ⟨5754,by decide⟩) (atomRight ⟨5754,by decide⟩) := by
  have hs : atomSpan ⟨5754,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5754,by decide⟩ = (⟨5860802081,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5754,by decide⟩ = (⟨16958589,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5754_0_0j0
  · exact n5754_0_0j1
  · exact n5754_0_0j2
  · exact n5754_0_0j3
  · exact n5754_0_0j4
  · exact n5754_0_0j5
  · exact n5754_0_0j6
  · exact n5754_0_0j7
  · exact n5754_0_0j8
  · exact n5754_0_0j9
  · exact n5754_0_0j10
private theorem n5755_0_0j0 : SpanFeatureComponent (atomOwner ⟨5755,by decide⟩) 129 (⟨16958589,26214400,by decide,by decide⟩ : ℚ) (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5755_0_0v (by simp) n5755_0_0t0
private theorem n5755_0_0j1 : SpanFeatureComponent (atomOwner ⟨5755,by decide⟩) 129 (⟨16958589,26214400,by decide,by decide⟩ : ℚ) (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5755_0_0v (by simp) n5755_0_0t1
private theorem n5755_0_0j2 : SpanFeatureComponent (atomOwner ⟨5755,by decide⟩) 129 (⟨16958589,26214400,by decide,by decide⟩ : ℚ) (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5755_0_0v (by simp) n5755_0_0t2
private theorem n5755_0_0j3 : SpanFeatureComponent (atomOwner ⟨5755,by decide⟩) 129 (⟨16958589,26214400,by decide,by decide⟩ : ℚ) (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5755_0_0v (by simp) n5755_0_0t3
private theorem n5755_0_0j5 : SpanFeatureComponent (atomOwner ⟨5755,by decide⟩) 129 (⟨16958589,26214400,by decide,by decide⟩ : ℚ) (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5755_0_0v (by simp) n5755_0_0t5
private theorem n5755_0_0j6 : SpanFeatureComponent (atomOwner ⟨5755,by decide⟩) 129 (⟨16958589,26214400,by decide,by decide⟩ : ℚ) (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5755_0_0v (fun _ => activeSpan129) n5755_0_0t6
private theorem n5755_0_0j7 : SpanFeatureComponent (atomOwner ⟨5755,by decide⟩) 129 (⟨16958589,26214400,by decide,by decide⟩ : ℚ) (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5755_0_0v (by simp) n5755_0_0t7
private theorem n5755_0_0j8 : SpanFeatureComponent (atomOwner ⟨5755,by decide⟩) 129 (⟨16958589,26214400,by decide,by decide⟩ : ℚ) (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5755_0_0v (by simp) n5755_0_0t8
private theorem n5755_0_0j9 : SpanFeatureComponent (atomOwner ⟨5755,by decide⟩) 129 (⟨16958589,26214400,by decide,by decide⟩ : ℚ) (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5755_0_0v (by simp) n5755_0_0t9
private theorem n5755_0_0j4 : SpanFeatureComponent (atomOwner ⟨5755,by decide⟩) 129 (⟨16958589,26214400,by decide,by decide⟩ : ℚ) (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5755_valid endpointValue5756_valid endpointPass5755_4
private theorem n5755_0_0j10 : SpanFeatureComponent (atomOwner ⟨5755,by decide⟩) 129 (⟨16958589,26214400,by decide,by decide⟩ : ℚ) (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5755_valid endpointValue5756_valid endpointPass5755_10
theorem atomReplay5755 : Numerics.SpanFeatureBounds (atomOwner ⟨5755,by decide⟩) (atomSpan ⟨5755,by decide⟩) (atomLeft ⟨5755,by decide⟩) (atomRight ⟨5755,by decide⟩) := by
  have hs : atomSpan ⟨5755,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5755,by decide⟩ = (⟨16958589,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5755,by decide⟩ = (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5755_0_0j0
  · exact n5755_0_0j1
  · exact n5755_0_0j2
  · exact n5755_0_0j3
  · exact n5755_0_0j4
  · exact n5755_0_0j5
  · exact n5755_0_0j6
  · exact n5755_0_0j7
  · exact n5755_0_0j8
  · exact n5755_0_0j9
  · exact n5755_0_0j10
private theorem n5756_0_0j0 : SpanFeatureComponent (atomOwner ⟨5756,by decide⟩) 129 (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5756_0_0v (by simp) n5756_0_0t0
private theorem n5756_0_0j1 : SpanFeatureComponent (atomOwner ⟨5756,by decide⟩) 129 (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5756_0_0v (by simp) n5756_0_0t1
private theorem n5756_0_0j2 : SpanFeatureComponent (atomOwner ⟨5756,by decide⟩) 129 (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5756_0_0v (by simp) n5756_0_0t2
private theorem n5756_0_0j3 : SpanFeatureComponent (atomOwner ⟨5756,by decide⟩) 129 (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5756_0_0v (by simp) n5756_0_0t3
private theorem n5756_0_0j5 : SpanFeatureComponent (atomOwner ⟨5756,by decide⟩) 129 (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5756_0_0v (by simp) n5756_0_0t5
private theorem n5756_0_0j6 : SpanFeatureComponent (atomOwner ⟨5756,by decide⟩) 129 (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5756_0_0v (fun _ => activeSpan129) n5756_0_0t6
private theorem n5756_0_0j7 : SpanFeatureComponent (atomOwner ⟨5756,by decide⟩) 129 (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5756_0_0v (by simp) n5756_0_0t7
private theorem n5756_0_0j8 : SpanFeatureComponent (atomOwner ⟨5756,by decide⟩) 129 (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5756_0_0v (by simp) n5756_0_0t8
private theorem n5756_0_0j9 : SpanFeatureComponent (atomOwner ⟨5756,by decide⟩) 129 (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5756_0_0v (by simp) n5756_0_0t9
private theorem n5756_0_0j4 : SpanFeatureComponent (atomOwner ⟨5756,by decide⟩) 129 (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5756_valid endpointValue5757_valid endpointPass5756_4
private theorem n5756_0_0j10 : SpanFeatureComponent (atomOwner ⟨5756,by decide⟩) 129 (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5756_valid endpointValue5757_valid endpointPass5756_10
theorem atomReplay5756 : Numerics.SpanFeatureBounds (atomOwner ⟨5756,by decide⟩) (atomSpan ⟨5756,by decide⟩) (atomLeft ⟨5756,by decide⟩) (atomRight ⟨5756,by decide⟩) := by
  have hs : atomSpan ⟨5756,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5756,by decide⟩ = (⟨29304873539,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5756,by decide⟩ = (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5756_0_0j0
  · exact n5756_0_0j1
  · exact n5756_0_0j2
  · exact n5756_0_0j3
  · exact n5756_0_0j4
  · exact n5756_0_0j5
  · exact n5756_0_0j6
  · exact n5756_0_0j7
  · exact n5756_0_0j8
  · exact n5756_0_0j9
  · exact n5756_0_0j10
private theorem n5757_0_0j0 : SpanFeatureComponent (atomOwner ⟨5757,by decide⟩) 129 (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5757_0_0v (by simp) n5757_0_0t0
private theorem n5757_0_0j1 : SpanFeatureComponent (atomOwner ⟨5757,by decide⟩) 129 (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5757_0_0v (by simp) n5757_0_0t1
private theorem n5757_0_0j2 : SpanFeatureComponent (atomOwner ⟨5757,by decide⟩) 129 (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5757_0_0v (by simp) n5757_0_0t2
private theorem n5757_0_0j3 : SpanFeatureComponent (atomOwner ⟨5757,by decide⟩) 129 (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5757_0_0v (by simp) n5757_0_0t3
private theorem n5757_0_0j5 : SpanFeatureComponent (atomOwner ⟨5757,by decide⟩) 129 (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5757_0_0v (by simp) n5757_0_0t5
private theorem n5757_0_0j6 : SpanFeatureComponent (atomOwner ⟨5757,by decide⟩) 129 (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5757_0_0v (fun _ => activeSpan129) n5757_0_0t6
private theorem n5757_0_0j7 : SpanFeatureComponent (atomOwner ⟨5757,by decide⟩) 129 (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5757_0_0v (by simp) n5757_0_0t7
private theorem n5757_0_0j8 : SpanFeatureComponent (atomOwner ⟨5757,by decide⟩) 129 (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5757_0_0v (by simp) n5757_0_0t8
private theorem n5757_0_0j9 : SpanFeatureComponent (atomOwner ⟨5757,by decide⟩) 129 (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5757_0_0v (by simp) n5757_0_0t9
private theorem n5757_0_0j4 : SpanFeatureComponent (atomOwner ⟨5757,by decide⟩) 129 (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5757_valid endpointValue5758_valid endpointPass5757_4
private theorem n5757_0_0j10 : SpanFeatureComponent (atomOwner ⟨5757,by decide⟩) 129 (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5757_valid endpointValue5758_valid endpointPass5757_10
theorem atomReplay5757 : Numerics.SpanFeatureBounds (atomOwner ⟨5757,by decide⟩) (atomSpan ⟨5757,by decide⟩) (atomLeft ⟨5757,by decide⟩) (atomRight ⟨5757,by decide⟩) := by
  have hs : atomSpan ⟨5757,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5757,by decide⟩ = (⟨732632641,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5757,by decide⟩ = (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5757_0_0j0
  · exact n5757_0_0j1
  · exact n5757_0_0j2
  · exact n5757_0_0j3
  · exact n5757_0_0j4
  · exact n5757_0_0j5
  · exact n5757_0_0j6
  · exact n5757_0_0j7
  · exact n5757_0_0j8
  · exact n5757_0_0j9
  · exact n5757_0_0j10
private theorem n5758_0_0j0 : SpanFeatureComponent (atomOwner ⟨5758,by decide⟩) 129 (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) (⟨11447723,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5758_0_0v (by simp) n5758_0_0t0
private theorem n5758_0_0j1 : SpanFeatureComponent (atomOwner ⟨5758,by decide⟩) 129 (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) (⟨11447723,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5758_0_0v (by simp) n5758_0_0t1
private theorem n5758_0_0j2 : SpanFeatureComponent (atomOwner ⟨5758,by decide⟩) 129 (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) (⟨11447723,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5758_0_0v (by simp) n5758_0_0t2
private theorem n5758_0_0j3 : SpanFeatureComponent (atomOwner ⟨5758,by decide⟩) 129 (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) (⟨11447723,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5758_0_0v (by simp) n5758_0_0t3
private theorem n5758_0_0j5 : SpanFeatureComponent (atomOwner ⟨5758,by decide⟩) 129 (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) (⟨11447723,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5758_0_0v (by simp) n5758_0_0t5
private theorem n5758_0_0j6 : SpanFeatureComponent (atomOwner ⟨5758,by decide⟩) 129 (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) (⟨11447723,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5758_0_0v (fun _ => activeSpan129) n5758_0_0t6
private theorem n5758_0_0j7 : SpanFeatureComponent (atomOwner ⟨5758,by decide⟩) 129 (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) (⟨11447723,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5758_0_0v (by simp) n5758_0_0t7
private theorem n5758_0_0j8 : SpanFeatureComponent (atomOwner ⟨5758,by decide⟩) 129 (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) (⟨11447723,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5758_0_0v (by simp) n5758_0_0t8
private theorem n5758_0_0j9 : SpanFeatureComponent (atomOwner ⟨5758,by decide⟩) 129 (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) (⟨11447723,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5758_0_0v (by simp) n5758_0_0t9
private theorem n5758_0_0j4 : SpanFeatureComponent (atomOwner ⟨5758,by decide⟩) 129 (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) (⟨11447723,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5758_valid endpointValue5759_valid endpointPass5758_4
private theorem n5758_0_0j10 : SpanFeatureComponent (atomOwner ⟨5758,by decide⟩) 129 (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) (⟨11447723,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5758_valid endpointValue5759_valid endpointPass5758_10
theorem atomReplay5758 : Numerics.SpanFeatureBounds (atomOwner ⟨5758,by decide⟩) (atomSpan ⟨5758,by decide⟩) (atomLeft ⟨5758,by decide⟩) (atomRight ⟨5758,by decide⟩) := by
  have hs : atomSpan ⟨5758,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5758,by decide⟩ = (⟨1085397707,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5758,by decide⟩ = (⟨11447723,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5758_0_0j0
  · exact n5758_0_0j1
  · exact n5758_0_0j2
  · exact n5758_0_0j3
  · exact n5758_0_0j4
  · exact n5758_0_0j5
  · exact n5758_0_0j6
  · exact n5758_0_0j7
  · exact n5758_0_0j8
  · exact n5758_0_0j9
  · exact n5758_0_0j10
private theorem n5759_0_0j0 : SpanFeatureComponent (atomOwner ⟨5759,by decide⟩) 129 (⟨11447723,17694720,by decide,by decide⟩ : ℚ) (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5759_0_0v (by simp) n5759_0_0t0
private theorem n5759_0_0j1 : SpanFeatureComponent (atomOwner ⟨5759,by decide⟩) 129 (⟨11447723,17694720,by decide,by decide⟩ : ℚ) (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5759_0_0v (by simp) n5759_0_0t1
private theorem n5759_0_0j2 : SpanFeatureComponent (atomOwner ⟨5759,by decide⟩) 129 (⟨11447723,17694720,by decide,by decide⟩ : ℚ) (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5759_0_0v (by simp) n5759_0_0t2
private theorem n5759_0_0j3 : SpanFeatureComponent (atomOwner ⟨5759,by decide⟩) 129 (⟨11447723,17694720,by decide,by decide⟩ : ℚ) (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5759_0_0v (by simp) n5759_0_0t3
private theorem n5759_0_0j5 : SpanFeatureComponent (atomOwner ⟨5759,by decide⟩) 129 (⟨11447723,17694720,by decide,by decide⟩ : ℚ) (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5759_0_0v (by simp) n5759_0_0t5
private theorem n5759_0_0j6 : SpanFeatureComponent (atomOwner ⟨5759,by decide⟩) 129 (⟨11447723,17694720,by decide,by decide⟩ : ℚ) (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5759_0_0v (fun _ => activeSpan129) n5759_0_0t6
private theorem n5759_0_0j7 : SpanFeatureComponent (atomOwner ⟨5759,by decide⟩) 129 (⟨11447723,17694720,by decide,by decide⟩ : ℚ) (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5759_0_0v (by simp) n5759_0_0t7
private theorem n5759_0_0j8 : SpanFeatureComponent (atomOwner ⟨5759,by decide⟩) 129 (⟨11447723,17694720,by decide,by decide⟩ : ℚ) (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5759_0_0v (by simp) n5759_0_0t8
private theorem n5759_0_0j9 : SpanFeatureComponent (atomOwner ⟨5759,by decide⟩) 129 (⟨11447723,17694720,by decide,by decide⟩ : ℚ) (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5759_0_0v (by simp) n5759_0_0t9
private theorem n5759_0_0j4 : SpanFeatureComponent (atomOwner ⟨5759,by decide⟩) 129 (⟨11447723,17694720,by decide,by decide⟩ : ℚ) (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5759_valid endpointValue5760_valid endpointPass5759_4
private theorem n5759_0_0j10 : SpanFeatureComponent (atomOwner ⟨5759,by decide⟩) 129 (⟨11447723,17694720,by decide,by decide⟩ : ℚ) (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5759_valid endpointValue5760_valid endpointPass5759_10
theorem atomReplay5759 : Numerics.SpanFeatureBounds (atomOwner ⟨5759,by decide⟩) (atomSpan ⟨5759,by decide⟩) (atomLeft ⟨5759,by decide⟩) (atomRight ⟨5759,by decide⟩) := by
  have hs : atomSpan ⟨5759,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5759,by decide⟩ = (⟨11447723,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5759,by decide⟩ = (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5759_0_0j0
  · exact n5759_0_0j1
  · exact n5759_0_0j2
  · exact n5759_0_0j3
  · exact n5759_0_0j4
  · exact n5759_0_0j5
  · exact n5759_0_0j6
  · exact n5759_0_0j7
  · exact n5759_0_0j8
  · exact n5759_0_0j9
  · exact n5759_0_0j10

theorem replayPart179 : CoversIndices AtomReplayed 5728 5760 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5728 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5728
  · intro h
    exact atomReplay5729
  · intro h
    exact atomReplay5730
  · intro h
    exact atomReplay5731
  · intro h
    exact atomReplay5732
  · intro h
    exact atomReplay5733
  · intro h
    exact atomReplay5734
  · intro h
    exact atomReplay5735
  · intro h
    exact atomReplay5736
  · intro h
    exact atomReplay5737
  · intro h
    exact atomReplay5738
  · intro h
    exact atomReplay5739
  · intro h
    exact atomReplay5740
  · intro h
    exact atomReplay5741
  · intro h
    exact atomReplay5742
  · intro h
    exact atomReplay5743
  · intro h
    exact atomReplay5744
  · intro h
    exact atomReplay5745
  · intro h
    exact atomReplay5746
  · intro h
    exact atomReplay5747
  · intro h
    exact atomReplay5748
  · intro h
    exact atomReplay5749
  · intro h
    exact atomReplay5750
  · intro h
    exact atomReplay5751
  · intro h
    exact atomReplay5752
  · intro h
    exact atomReplay5753
  · intro h
    exact atomReplay5754
  · intro h
    exact atomReplay5755
  · intro h
    exact atomReplay5756
  · intro h
    exact atomReplay5757
  · intro h
    exact atomReplay5758
  · intro h
    exact atomReplay5759
end Frankl.CertificateFeature
