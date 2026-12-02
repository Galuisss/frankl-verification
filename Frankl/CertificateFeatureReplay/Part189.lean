import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part189
import Frankl.CertificateFeatureReplay.Part187
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6048_0_0j0 : SpanFeatureComponent (atomOwner ⟨6048,by decide⟩) 129 (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) (⟨27242101,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6048_0_0v (by simp) n6048_0_0t0
private theorem n6048_0_0j1 : SpanFeatureComponent (atomOwner ⟨6048,by decide⟩) 129 (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) (⟨27242101,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6048_0_0v (by simp) n6048_0_0t1
private theorem n6048_0_0j2 : SpanFeatureComponent (atomOwner ⟨6048,by decide⟩) 129 (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) (⟨27242101,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6048_0_0v (by simp) n6048_0_0t2
private theorem n6048_0_0j3 : SpanFeatureComponent (atomOwner ⟨6048,by decide⟩) 129 (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) (⟨27242101,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6048_0_0v (by simp) n6048_0_0t3
private theorem n6048_0_0j5 : SpanFeatureComponent (atomOwner ⟨6048,by decide⟩) 129 (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) (⟨27242101,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6048_0_0v (by simp) n6048_0_0t5
private theorem n6048_0_0j6 : SpanFeatureComponent (atomOwner ⟨6048,by decide⟩) 129 (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) (⟨27242101,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6048_0_0v (fun _ => activeSpan129) n6048_0_0t6
private theorem n6048_0_0j7 : SpanFeatureComponent (atomOwner ⟨6048,by decide⟩) 129 (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) (⟨27242101,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6048_0_0v (by simp) n6048_0_0t7
private theorem n6048_0_0j8 : SpanFeatureComponent (atomOwner ⟨6048,by decide⟩) 129 (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) (⟨27242101,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6048_0_0v (by simp) n6048_0_0t8
private theorem n6048_0_0j9 : SpanFeatureComponent (atomOwner ⟨6048,by decide⟩) 129 (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) (⟨27242101,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6048_0_0v (by simp) n6048_0_0t9
private theorem n6048_0_0j4 : SpanFeatureComponent (atomOwner ⟨6048,by decide⟩) 129 (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) (⟨27242101,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6048_valid endpointValue6049_valid endpointPass6048_4
private theorem n6048_0_0j10 : SpanFeatureComponent (atomOwner ⟨6048,by decide⟩) 129 (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) (⟨27242101,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6048_valid endpointValue6049_valid endpointPass6048_10
theorem atomReplay6048 : Numerics.SpanFeatureBounds (atomOwner ⟨6048,by decide⟩) (atomSpan ⟨6048,by decide⟩) (atomLeft ⟨6048,by decide⟩) (atomRight ⟨6048,by decide⟩) := by
  have hs : atomSpan ⟨6048,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6048,by decide⟩ = (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6048,by decide⟩ = (⟨27242101,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6048_0_0j0
  · exact n6048_0_0j1
  · exact n6048_0_0j2
  · exact n6048_0_0j3
  · exact n6048_0_0j4
  · exact n6048_0_0j5
  · exact n6048_0_0j6
  · exact n6048_0_0j7
  · exact n6048_0_0j8
  · exact n6048_0_0j9
  · exact n6048_0_0j10
private theorem n6049_0_0j0 : SpanFeatureComponent (atomOwner ⟨6049,by decide⟩) 129 (⟨27242101,41943040,by decide,by decide⟩ : ℚ) (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6049_0_0v (by simp) n6049_0_0t0
private theorem n6049_0_0j1 : SpanFeatureComponent (atomOwner ⟨6049,by decide⟩) 129 (⟨27242101,41943040,by decide,by decide⟩ : ℚ) (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6049_0_0v (by simp) n6049_0_0t1
private theorem n6049_0_0j2 : SpanFeatureComponent (atomOwner ⟨6049,by decide⟩) 129 (⟨27242101,41943040,by decide,by decide⟩ : ℚ) (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6049_0_0v (by simp) n6049_0_0t2
private theorem n6049_0_0j3 : SpanFeatureComponent (atomOwner ⟨6049,by decide⟩) 129 (⟨27242101,41943040,by decide,by decide⟩ : ℚ) (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6049_0_0v (by simp) n6049_0_0t3
private theorem n6049_0_0j5 : SpanFeatureComponent (atomOwner ⟨6049,by decide⟩) 129 (⟨27242101,41943040,by decide,by decide⟩ : ℚ) (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6049_0_0v (by simp) n6049_0_0t5
private theorem n6049_0_0j6 : SpanFeatureComponent (atomOwner ⟨6049,by decide⟩) 129 (⟨27242101,41943040,by decide,by decide⟩ : ℚ) (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6049_0_0v (fun _ => activeSpan129) n6049_0_0t6
private theorem n6049_0_0j7 : SpanFeatureComponent (atomOwner ⟨6049,by decide⟩) 129 (⟨27242101,41943040,by decide,by decide⟩ : ℚ) (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6049_0_0v (by simp) n6049_0_0t7
private theorem n6049_0_0j8 : SpanFeatureComponent (atomOwner ⟨6049,by decide⟩) 129 (⟨27242101,41943040,by decide,by decide⟩ : ℚ) (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6049_0_0v (by simp) n6049_0_0t8
private theorem n6049_0_0j9 : SpanFeatureComponent (atomOwner ⟨6049,by decide⟩) 129 (⟨27242101,41943040,by decide,by decide⟩ : ℚ) (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6049_0_0v (by simp) n6049_0_0t9
private theorem n6049_0_0j4 : SpanFeatureComponent (atomOwner ⟨6049,by decide⟩) 129 (⟨27242101,41943040,by decide,by decide⟩ : ℚ) (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6049_valid endpointValue6050_valid endpointPass6049_4
private theorem n6049_0_0j10 : SpanFeatureComponent (atomOwner ⟨6049,by decide⟩) 129 (⟨27242101,41943040,by decide,by decide⟩ : ℚ) (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6049_valid endpointValue6050_valid endpointPass6049_10
theorem atomReplay6049 : Numerics.SpanFeatureBounds (atomOwner ⟨6049,by decide⟩) (atomSpan ⟨6049,by decide⟩) (atomLeft ⟨6049,by decide⟩) (atomRight ⟨6049,by decide⟩) := by
  have hs : atomSpan ⟨6049,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6049,by decide⟩ = (⟨27242101,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6049,by decide⟩ = (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6049_0_0j0
  · exact n6049_0_0j1
  · exact n6049_0_0j2
  · exact n6049_0_0j3
  · exact n6049_0_0j4
  · exact n6049_0_0j5
  · exact n6049_0_0j6
  · exact n6049_0_0j7
  · exact n6049_0_0j8
  · exact n6049_0_0j9
  · exact n6049_0_0j10
private theorem n6050_0_0j0 : SpanFeatureComponent (atomOwner ⟨6050,by decide⟩) 129 (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) (⟨459719101,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6050_0_0v (by simp) n6050_0_0t0
private theorem n6050_0_0j1 : SpanFeatureComponent (atomOwner ⟨6050,by decide⟩) 129 (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) (⟨459719101,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6050_0_0v (by simp) n6050_0_0t1
private theorem n6050_0_0j2 : SpanFeatureComponent (atomOwner ⟨6050,by decide⟩) 129 (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) (⟨459719101,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6050_0_0v (by simp) n6050_0_0t2
private theorem n6050_0_0j3 : SpanFeatureComponent (atomOwner ⟨6050,by decide⟩) 129 (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) (⟨459719101,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6050_0_0v (by simp) n6050_0_0t3
private theorem n6050_0_0j5 : SpanFeatureComponent (atomOwner ⟨6050,by decide⟩) 129 (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) (⟨459719101,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6050_0_0v (by simp) n6050_0_0t5
private theorem n6050_0_0j6 : SpanFeatureComponent (atomOwner ⟨6050,by decide⟩) 129 (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) (⟨459719101,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6050_0_0v (fun _ => activeSpan129) n6050_0_0t6
private theorem n6050_0_0j7 : SpanFeatureComponent (atomOwner ⟨6050,by decide⟩) 129 (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) (⟨459719101,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6050_0_0v (by simp) n6050_0_0t7
private theorem n6050_0_0j8 : SpanFeatureComponent (atomOwner ⟨6050,by decide⟩) 129 (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) (⟨459719101,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6050_0_0v (by simp) n6050_0_0t8
private theorem n6050_0_0j9 : SpanFeatureComponent (atomOwner ⟨6050,by decide⟩) 129 (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) (⟨459719101,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6050_0_0v (by simp) n6050_0_0t9
private theorem n6050_0_0j4 : SpanFeatureComponent (atomOwner ⟨6050,by decide⟩) 129 (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) (⟨459719101,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6050_valid endpointValue6051_valid endpointPass6050_4
private theorem n6050_0_0j10 : SpanFeatureComponent (atomOwner ⟨6050,by decide⟩) 129 (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) (⟨459719101,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6050_valid endpointValue6051_valid endpointPass6050_10
theorem atomReplay6050 : Numerics.SpanFeatureBounds (atomOwner ⟨6050,by decide⟩) (atomSpan ⟨6050,by decide⟩) (atomLeft ⟨6050,by decide⟩) (atomRight ⟨6050,by decide⟩) := by
  have hs : atomSpan ⟨6050,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6050,by decide⟩ = (⟨29421746477,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6050,by decide⟩ = (⟨459719101,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6050_0_0j0
  · exact n6050_0_0j1
  · exact n6050_0_0j2
  · exact n6050_0_0j3
  · exact n6050_0_0j4
  · exact n6050_0_0j5
  · exact n6050_0_0j6
  · exact n6050_0_0j7
  · exact n6050_0_0j8
  · exact n6050_0_0j9
  · exact n6050_0_0j10
private theorem n6051_0_0j0 : SpanFeatureComponent (atomOwner ⟨6051,by decide⟩) 129 (⟨459719101,707788800,by decide,by decide⟩ : ℚ) (⟨217942941,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6051_0_0v (by simp) n6051_0_0t0
private theorem n6051_0_0j1 : SpanFeatureComponent (atomOwner ⟨6051,by decide⟩) 129 (⟨459719101,707788800,by decide,by decide⟩ : ℚ) (⟨217942941,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6051_0_0v (by simp) n6051_0_0t1
private theorem n6051_0_0j2 : SpanFeatureComponent (atomOwner ⟨6051,by decide⟩) 129 (⟨459719101,707788800,by decide,by decide⟩ : ℚ) (⟨217942941,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6051_0_0v (by simp) n6051_0_0t2
private theorem n6051_0_0j3 : SpanFeatureComponent (atomOwner ⟨6051,by decide⟩) 129 (⟨459719101,707788800,by decide,by decide⟩ : ℚ) (⟨217942941,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6051_0_0v (by simp) n6051_0_0t3
private theorem n6051_0_0j5 : SpanFeatureComponent (atomOwner ⟨6051,by decide⟩) 129 (⟨459719101,707788800,by decide,by decide⟩ : ℚ) (⟨217942941,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6051_0_0v (by simp) n6051_0_0t5
private theorem n6051_0_0j6 : SpanFeatureComponent (atomOwner ⟨6051,by decide⟩) 129 (⟨459719101,707788800,by decide,by decide⟩ : ℚ) (⟨217942941,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6051_0_0v (fun _ => activeSpan129) n6051_0_0t6
private theorem n6051_0_0j7 : SpanFeatureComponent (atomOwner ⟨6051,by decide⟩) 129 (⟨459719101,707788800,by decide,by decide⟩ : ℚ) (⟨217942941,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6051_0_0v (by simp) n6051_0_0t7
private theorem n6051_0_0j8 : SpanFeatureComponent (atomOwner ⟨6051,by decide⟩) 129 (⟨459719101,707788800,by decide,by decide⟩ : ℚ) (⟨217942941,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6051_0_0v (by simp) n6051_0_0t8
private theorem n6051_0_0j9 : SpanFeatureComponent (atomOwner ⟨6051,by decide⟩) 129 (⟨459719101,707788800,by decide,by decide⟩ : ℚ) (⟨217942941,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6051_0_0v (by simp) n6051_0_0t9
private theorem n6051_0_0j4 : SpanFeatureComponent (atomOwner ⟨6051,by decide⟩) 129 (⟨459719101,707788800,by decide,by decide⟩ : ℚ) (⟨217942941,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6051_valid endpointValue6052_valid endpointPass6051_4
private theorem n6051_0_0j10 : SpanFeatureComponent (atomOwner ⟨6051,by decide⟩) 129 (⟨459719101,707788800,by decide,by decide⟩ : ℚ) (⟨217942941,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6051_valid endpointValue6052_valid endpointPass6051_10
theorem atomReplay6051 : Numerics.SpanFeatureBounds (atomOwner ⟨6051,by decide⟩) (atomSpan ⟨6051,by decide⟩) (atomLeft ⟨6051,by decide⟩) (atomRight ⟨6051,by decide⟩) := by
  have hs : atomSpan ⟨6051,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6051,by decide⟩ = (⟨459719101,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6051,by decide⟩ = (⟨217942941,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6051_0_0j0
  · exact n6051_0_0j1
  · exact n6051_0_0j2
  · exact n6051_0_0j3
  · exact n6051_0_0j4
  · exact n6051_0_0j5
  · exact n6051_0_0j6
  · exact n6051_0_0j7
  · exact n6051_0_0j8
  · exact n6051_0_0j9
  · exact n6051_0_0j10
private theorem n6052_0_0j0 : SpanFeatureComponent (atomOwner ⟨6052,by decide⟩) 129 (⟨217942941,335544320,by decide,by decide⟩ : ℚ) (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6052_0_0v (by simp) n6052_0_0t0
private theorem n6052_0_0j1 : SpanFeatureComponent (atomOwner ⟨6052,by decide⟩) 129 (⟨217942941,335544320,by decide,by decide⟩ : ℚ) (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6052_0_0v (by simp) n6052_0_0t1
private theorem n6052_0_0j2 : SpanFeatureComponent (atomOwner ⟨6052,by decide⟩) 129 (⟨217942941,335544320,by decide,by decide⟩ : ℚ) (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6052_0_0v (by simp) n6052_0_0t2
private theorem n6052_0_0j3 : SpanFeatureComponent (atomOwner ⟨6052,by decide⟩) 129 (⟨217942941,335544320,by decide,by decide⟩ : ℚ) (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6052_0_0v (by simp) n6052_0_0t3
private theorem n6052_0_0j5 : SpanFeatureComponent (atomOwner ⟨6052,by decide⟩) 129 (⟨217942941,335544320,by decide,by decide⟩ : ℚ) (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6052_0_0v (by simp) n6052_0_0t5
private theorem n6052_0_0j6 : SpanFeatureComponent (atomOwner ⟨6052,by decide⟩) 129 (⟨217942941,335544320,by decide,by decide⟩ : ℚ) (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6052_0_0v (fun _ => activeSpan129) n6052_0_0t6
private theorem n6052_0_0j7 : SpanFeatureComponent (atomOwner ⟨6052,by decide⟩) 129 (⟨217942941,335544320,by decide,by decide⟩ : ℚ) (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6052_0_0v (by simp) n6052_0_0t7
private theorem n6052_0_0j8 : SpanFeatureComponent (atomOwner ⟨6052,by decide⟩) 129 (⟨217942941,335544320,by decide,by decide⟩ : ℚ) (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6052_0_0v (by simp) n6052_0_0t8
private theorem n6052_0_0j9 : SpanFeatureComponent (atomOwner ⟨6052,by decide⟩) 129 (⟨217942941,335544320,by decide,by decide⟩ : ℚ) (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6052_0_0v (by simp) n6052_0_0t9
private theorem n6052_0_0j4 : SpanFeatureComponent (atomOwner ⟨6052,by decide⟩) 129 (⟨217942941,335544320,by decide,by decide⟩ : ℚ) (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6052_valid endpointValue6053_valid endpointPass6052_4
private theorem n6052_0_0j10 : SpanFeatureComponent (atomOwner ⟨6052,by decide⟩) 129 (⟨217942941,335544320,by decide,by decide⟩ : ℚ) (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6052_valid endpointValue6053_valid endpointPass6052_10
theorem atomReplay6052 : Numerics.SpanFeatureBounds (atomOwner ⟨6052,by decide⟩) (atomSpan ⟨6052,by decide⟩) (atomLeft ⟨6052,by decide⟩) (atomRight ⟨6052,by decide⟩) := by
  have hs : atomSpan ⟨6052,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6052,by decide⟩ = (⟨217942941,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6052,by decide⟩ = (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6052_0_0j0
  · exact n6052_0_0j1
  · exact n6052_0_0j2
  · exact n6052_0_0j3
  · exact n6052_0_0j4
  · exact n6052_0_0j5
  · exact n6052_0_0j6
  · exact n6052_0_0j7
  · exact n6052_0_0j8
  · exact n6052_0_0j9
  · exact n6052_0_0j10
private theorem n6053_0_0j0 : SpanFeatureComponent (atomOwner ⟨6053,by decide⟩) 129 (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6053_0_0v (by simp) n6053_0_0t0
private theorem n6053_0_0j1 : SpanFeatureComponent (atomOwner ⟨6053,by decide⟩) 129 (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6053_0_0v (by simp) n6053_0_0t1
private theorem n6053_0_0j2 : SpanFeatureComponent (atomOwner ⟨6053,by decide⟩) 129 (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6053_0_0v (by simp) n6053_0_0t2
private theorem n6053_0_0j3 : SpanFeatureComponent (atomOwner ⟨6053,by decide⟩) 129 (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6053_0_0v (by simp) n6053_0_0t3
private theorem n6053_0_0j5 : SpanFeatureComponent (atomOwner ⟨6053,by decide⟩) 129 (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6053_0_0v (by simp) n6053_0_0t5
private theorem n6053_0_0j6 : SpanFeatureComponent (atomOwner ⟨6053,by decide⟩) 129 (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6053_0_0v (fun _ => activeSpan129) n6053_0_0t6
private theorem n6053_0_0j7 : SpanFeatureComponent (atomOwner ⟨6053,by decide⟩) 129 (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6053_0_0v (by simp) n6053_0_0t7
private theorem n6053_0_0j8 : SpanFeatureComponent (atomOwner ⟨6053,by decide⟩) 129 (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6053_0_0v (by simp) n6053_0_0t8
private theorem n6053_0_0j9 : SpanFeatureComponent (atomOwner ⟨6053,by decide⟩) 129 (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6053_0_0v (by simp) n6053_0_0t9
private theorem n6053_0_0j4 : SpanFeatureComponent (atomOwner ⟨6053,by decide⟩) 129 (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6053_valid endpointValue6054_valid endpointPass6053_4
private theorem n6053_0_0j10 : SpanFeatureComponent (atomOwner ⟨6053,by decide⟩) 129 (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6053_valid endpointValue6054_valid endpointPass6053_10
theorem atomReplay6053 : Numerics.SpanFeatureBounds (atomOwner ⟨6053,by decide⟩) (atomSpan ⟨6053,by decide⟩) (atomLeft ⟨6053,by decide⟩) (atomRight ⟨6053,by decide⟩) := by
  have hs : atomSpan ⟨6053,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6053,by decide⟩ = (⟨3677821273,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6053,by decide⟩ = (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6053_0_0j0
  · exact n6053_0_0j1
  · exact n6053_0_0j2
  · exact n6053_0_0j3
  · exact n6053_0_0j4
  · exact n6053_0_0j5
  · exact n6053_0_0j6
  · exact n6053_0_0j7
  · exact n6053_0_0j8
  · exact n6053_0_0j9
  · exact n6053_0_0j10
private theorem n6054_0_0j0 : SpanFeatureComponent (atomOwner ⟨6054,by decide⟩) 129 (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) (⟨266051,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6054_0_0v (by simp) n6054_0_0t0
private theorem n6054_0_0j1 : SpanFeatureComponent (atomOwner ⟨6054,by decide⟩) 129 (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) (⟨266051,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6054_0_0v (by simp) n6054_0_0t1
private theorem n6054_0_0j2 : SpanFeatureComponent (atomOwner ⟨6054,by decide⟩) 129 (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) (⟨266051,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6054_0_0v (by simp) n6054_0_0t2
private theorem n6054_0_0j3 : SpanFeatureComponent (atomOwner ⟨6054,by decide⟩) 129 (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) (⟨266051,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6054_0_0v (by simp) n6054_0_0t3
private theorem n6054_0_0j5 : SpanFeatureComponent (atomOwner ⟨6054,by decide⟩) 129 (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) (⟨266051,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6054_0_0v (by simp) n6054_0_0t5
private theorem n6054_0_0j6 : SpanFeatureComponent (atomOwner ⟨6054,by decide⟩) 129 (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) (⟨266051,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6054_0_0v (fun _ => activeSpan129) n6054_0_0t6
private theorem n6054_0_0j7 : SpanFeatureComponent (atomOwner ⟨6054,by decide⟩) 129 (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) (⟨266051,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6054_0_0v (by simp) n6054_0_0t7
private theorem n6054_0_0j8 : SpanFeatureComponent (atomOwner ⟨6054,by decide⟩) 129 (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) (⟨266051,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6054_0_0v (by simp) n6054_0_0t8
private theorem n6054_0_0j9 : SpanFeatureComponent (atomOwner ⟨6054,by decide⟩) 129 (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) (⟨266051,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6054_0_0v (by simp) n6054_0_0t9
private theorem n6054_0_0j4 : SpanFeatureComponent (atomOwner ⟨6054,by decide⟩) 129 (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) (⟨266051,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6054_valid endpointValue6055_valid endpointPass6054_4
private theorem n6054_0_0j10 : SpanFeatureComponent (atomOwner ⟨6054,by decide⟩) 129 (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) (⟨266051,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6054_valid endpointValue6055_valid endpointPass6054_10
theorem atomReplay6054 : Numerics.SpanFeatureBounds (atomOwner ⟨6054,by decide⟩) (atomSpan ⟨6054,by decide⟩) (atomLeft ⟨6054,by decide⟩) (atomRight ⟨6054,by decide⟩) := by
  have hs : atomSpan ⟨6054,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6054,by decide⟩ = (⟨5884568381,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6054,by decide⟩ = (⟨266051,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6054_0_0j0
  · exact n6054_0_0j1
  · exact n6054_0_0j2
  · exact n6054_0_0j3
  · exact n6054_0_0j4
  · exact n6054_0_0j5
  · exact n6054_0_0j6
  · exact n6054_0_0j7
  · exact n6054_0_0j8
  · exact n6054_0_0j9
  · exact n6054_0_0j10
private theorem n6055_0_0j0 : SpanFeatureComponent (atomOwner ⟨6055,by decide⟩) 129 (⟨266051,409600,by decide,by decide⟩ : ℚ) (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6055_0_0v (by simp) n6055_0_0t0
private theorem n6055_0_0j1 : SpanFeatureComponent (atomOwner ⟨6055,by decide⟩) 129 (⟨266051,409600,by decide,by decide⟩ : ℚ) (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6055_0_0v (by simp) n6055_0_0t1
private theorem n6055_0_0j2 : SpanFeatureComponent (atomOwner ⟨6055,by decide⟩) 129 (⟨266051,409600,by decide,by decide⟩ : ℚ) (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6055_0_0v (by simp) n6055_0_0t2
private theorem n6055_0_0j3 : SpanFeatureComponent (atomOwner ⟨6055,by decide⟩) 129 (⟨266051,409600,by decide,by decide⟩ : ℚ) (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6055_0_0v (by simp) n6055_0_0t3
private theorem n6055_0_0j5 : SpanFeatureComponent (atomOwner ⟨6055,by decide⟩) 129 (⟨266051,409600,by decide,by decide⟩ : ℚ) (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6055_0_0v (by simp) n6055_0_0t5
private theorem n6055_0_0j6 : SpanFeatureComponent (atomOwner ⟨6055,by decide⟩) 129 (⟨266051,409600,by decide,by decide⟩ : ℚ) (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6055_0_0v (fun _ => activeSpan129) n6055_0_0t6
private theorem n6055_0_0j7 : SpanFeatureComponent (atomOwner ⟨6055,by decide⟩) 129 (⟨266051,409600,by decide,by decide⟩ : ℚ) (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6055_0_0v (by simp) n6055_0_0t7
private theorem n6055_0_0j8 : SpanFeatureComponent (atomOwner ⟨6055,by decide⟩) 129 (⟨266051,409600,by decide,by decide⟩ : ℚ) (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6055_0_0v (by simp) n6055_0_0t8
private theorem n6055_0_0j9 : SpanFeatureComponent (atomOwner ⟨6055,by decide⟩) 129 (⟨266051,409600,by decide,by decide⟩ : ℚ) (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6055_0_0v (by simp) n6055_0_0t9
private theorem n6055_0_0j4 : SpanFeatureComponent (atomOwner ⟨6055,by decide⟩) 129 (⟨266051,409600,by decide,by decide⟩ : ℚ) (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6055_valid endpointValue6056_valid endpointPass6055_4
private theorem n6055_0_0j10 : SpanFeatureComponent (atomOwner ⟨6055,by decide⟩) 129 (⟨266051,409600,by decide,by decide⟩ : ℚ) (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6055_valid endpointValue6056_valid endpointPass6055_10
theorem atomReplay6055 : Numerics.SpanFeatureBounds (atomOwner ⟨6055,by decide⟩) (atomSpan ⟨6055,by decide⟩) (atomLeft ⟨6055,by decide⟩) (atomRight ⟨6055,by decide⟩) := by
  have hs : atomSpan ⟨6055,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6055,by decide⟩ = (⟨266051,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6055,by decide⟩ = (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6055_0_0j0
  · exact n6055_0_0j1
  · exact n6055_0_0j2
  · exact n6055_0_0j3
  · exact n6055_0_0j4
  · exact n6055_0_0j5
  · exact n6055_0_0j6
  · exact n6055_0_0j7
  · exact n6055_0_0j8
  · exact n6055_0_0j9
  · exact n6055_0_0j10
private theorem n6056_0_0j0 : SpanFeatureComponent (atomOwner ⟨6056,by decide⟩) 129 (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6056_0_0v (by simp) n6056_0_0t0
private theorem n6056_0_0j1 : SpanFeatureComponent (atomOwner ⟨6056,by decide⟩) 129 (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6056_0_0v (by simp) n6056_0_0t1
private theorem n6056_0_0j2 : SpanFeatureComponent (atomOwner ⟨6056,by decide⟩) 129 (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6056_0_0v (by simp) n6056_0_0t2
private theorem n6056_0_0j3 : SpanFeatureComponent (atomOwner ⟨6056,by decide⟩) 129 (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6056_0_0v (by simp) n6056_0_0t3
private theorem n6056_0_0j5 : SpanFeatureComponent (atomOwner ⟨6056,by decide⟩) 129 (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6056_0_0v (by simp) n6056_0_0t5
private theorem n6056_0_0j6 : SpanFeatureComponent (atomOwner ⟨6056,by decide⟩) 129 (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6056_0_0v (fun _ => activeSpan129) n6056_0_0t6
private theorem n6056_0_0j7 : SpanFeatureComponent (atomOwner ⟨6056,by decide⟩) 129 (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6056_0_0v (by simp) n6056_0_0t7
private theorem n6056_0_0j8 : SpanFeatureComponent (atomOwner ⟨6056,by decide⟩) 129 (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6056_0_0v (by simp) n6056_0_0t8
private theorem n6056_0_0j9 : SpanFeatureComponent (atomOwner ⟨6056,by decide⟩) 129 (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6056_0_0v (by simp) n6056_0_0t9
private theorem n6056_0_0j4 : SpanFeatureComponent (atomOwner ⟨6056,by decide⟩) 129 (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6056_valid endpointValue6057_valid endpointPass6056_4
private theorem n6056_0_0j10 : SpanFeatureComponent (atomOwner ⟨6056,by decide⟩) 129 (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6056_valid endpointValue6057_valid endpointPass6056_10
theorem atomReplay6056 : Numerics.SpanFeatureBounds (atomOwner ⟨6056,by decide⟩) (atomSpan ⟨6056,by decide⟩) (atomLeft ⟨6056,by decide⟩) (atomRight ⟨6056,by decide⟩) := by
  have hs : atomSpan ⟨6056,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6056,by decide⟩ = (⟨29423381039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6056,by decide⟩ = (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6056_0_0j0
  · exact n6056_0_0j1
  · exact n6056_0_0j2
  · exact n6056_0_0j3
  · exact n6056_0_0j4
  · exact n6056_0_0j5
  · exact n6056_0_0j6
  · exact n6056_0_0j7
  · exact n6056_0_0j8
  · exact n6056_0_0j9
  · exact n6056_0_0j10
private theorem n6057_0_0j0 : SpanFeatureComponent (atomOwner ⟨6057,by decide⟩) 129 (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6057_0_0v (by simp) n6057_0_0t0
private theorem n6057_0_0j1 : SpanFeatureComponent (atomOwner ⟨6057,by decide⟩) 129 (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6057_0_0v (by simp) n6057_0_0t1
private theorem n6057_0_0j2 : SpanFeatureComponent (atomOwner ⟨6057,by decide⟩) 129 (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6057_0_0v (by simp) n6057_0_0t2
private theorem n6057_0_0j3 : SpanFeatureComponent (atomOwner ⟨6057,by decide⟩) 129 (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6057_0_0v (by simp) n6057_0_0t3
private theorem n6057_0_0j5 : SpanFeatureComponent (atomOwner ⟨6057,by decide⟩) 129 (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6057_0_0v (by simp) n6057_0_0t5
private theorem n6057_0_0j6 : SpanFeatureComponent (atomOwner ⟨6057,by decide⟩) 129 (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6057_0_0v (fun _ => activeSpan129) n6057_0_0t6
private theorem n6057_0_0j7 : SpanFeatureComponent (atomOwner ⟨6057,by decide⟩) 129 (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6057_0_0v (by simp) n6057_0_0t7
private theorem n6057_0_0j8 : SpanFeatureComponent (atomOwner ⟨6057,by decide⟩) 129 (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6057_0_0v (by simp) n6057_0_0t8
private theorem n6057_0_0j9 : SpanFeatureComponent (atomOwner ⟨6057,by decide⟩) 129 (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6057_0_0v (by simp) n6057_0_0t9
private theorem n6057_0_0j4 : SpanFeatureComponent (atomOwner ⟨6057,by decide⟩) 129 (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6057_valid endpointValue6058_valid endpointPass6057_4
private theorem n6057_0_0j10 : SpanFeatureComponent (atomOwner ⟨6057,by decide⟩) 129 (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6057_valid endpointValue6058_valid endpointPass6057_10
theorem atomReplay6057 : Numerics.SpanFeatureBounds (atomOwner ⟨6057,by decide⟩) (atomSpan ⟨6057,by decide⟩) (atomLeft ⟨6057,by decide⟩) (atomRight ⟨6057,by decide⟩) := by
  have hs : atomSpan ⟨6057,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6057,by decide⟩ = (⟨735591211,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6057,by decide⟩ = (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6057_0_0j0
  · exact n6057_0_0j1
  · exact n6057_0_0j2
  · exact n6057_0_0j3
  · exact n6057_0_0j4
  · exact n6057_0_0j5
  · exact n6057_0_0j6
  · exact n6057_0_0j7
  · exact n6057_0_0j8
  · exact n6057_0_0j9
  · exact n6057_0_0j10
private theorem n6058_0_0j0 : SpanFeatureComponent (atomOwner ⟨6058,by decide⟩) 129 (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) (⟨91950559,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6058_0_0v (by simp) n6058_0_0t0
private theorem n6058_0_0j1 : SpanFeatureComponent (atomOwner ⟨6058,by decide⟩) 129 (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) (⟨91950559,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6058_0_0v (by simp) n6058_0_0t1
private theorem n6058_0_0j2 : SpanFeatureComponent (atomOwner ⟨6058,by decide⟩) 129 (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) (⟨91950559,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6058_0_0v (by simp) n6058_0_0t2
private theorem n6058_0_0j3 : SpanFeatureComponent (atomOwner ⟨6058,by decide⟩) 129 (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) (⟨91950559,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6058_0_0v (by simp) n6058_0_0t3
private theorem n6058_0_0j5 : SpanFeatureComponent (atomOwner ⟨6058,by decide⟩) 129 (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) (⟨91950559,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6058_0_0v (by simp) n6058_0_0t5
private theorem n6058_0_0j6 : SpanFeatureComponent (atomOwner ⟨6058,by decide⟩) 129 (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) (⟨91950559,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6058_0_0v (fun _ => activeSpan129) n6058_0_0t6
private theorem n6058_0_0j7 : SpanFeatureComponent (atomOwner ⟨6058,by decide⟩) 129 (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) (⟨91950559,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6058_0_0v (by simp) n6058_0_0t7
private theorem n6058_0_0j8 : SpanFeatureComponent (atomOwner ⟨6058,by decide⟩) 129 (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) (⟨91950559,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6058_0_0v (by simp) n6058_0_0t8
private theorem n6058_0_0j9 : SpanFeatureComponent (atomOwner ⟨6058,by decide⟩) 129 (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) (⟨91950559,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6058_0_0v (by simp) n6058_0_0t9
private theorem n6058_0_0j4 : SpanFeatureComponent (atomOwner ⟨6058,by decide⟩) 129 (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) (⟨91950559,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6058_valid endpointValue6059_valid endpointPass6058_4
private theorem n6058_0_0j10 : SpanFeatureComponent (atomOwner ⟨6058,by decide⟩) 129 (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) (⟨91950559,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6058_valid endpointValue6059_valid endpointPass6058_10
theorem atomReplay6058 : Numerics.SpanFeatureBounds (atomOwner ⟨6058,by decide⟩) (atomSpan ⟨6058,by decide⟩) (atomLeft ⟨6058,by decide⟩) (atomRight ⟨6058,by decide⟩) := by
  have hs : atomSpan ⟨6058,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6058,by decide⟩ = (⟨1089774607,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6058,by decide⟩ = (⟨91950559,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6058_0_0j0
  · exact n6058_0_0j1
  · exact n6058_0_0j2
  · exact n6058_0_0j3
  · exact n6058_0_0j4
  · exact n6058_0_0j5
  · exact n6058_0_0j6
  · exact n6058_0_0j7
  · exact n6058_0_0j8
  · exact n6058_0_0j9
  · exact n6058_0_0j10
private theorem n6059_0_0j0 : SpanFeatureComponent (atomOwner ⟨6059,by decide⟩) 129 (⟨91950559,141557760,by decide,by decide⟩ : ℚ) (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6059_0_0v (by simp) n6059_0_0t0
private theorem n6059_0_0j1 : SpanFeatureComponent (atomOwner ⟨6059,by decide⟩) 129 (⟨91950559,141557760,by decide,by decide⟩ : ℚ) (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6059_0_0v (by simp) n6059_0_0t1
private theorem n6059_0_0j2 : SpanFeatureComponent (atomOwner ⟨6059,by decide⟩) 129 (⟨91950559,141557760,by decide,by decide⟩ : ℚ) (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6059_0_0v (by simp) n6059_0_0t2
private theorem n6059_0_0j3 : SpanFeatureComponent (atomOwner ⟨6059,by decide⟩) 129 (⟨91950559,141557760,by decide,by decide⟩ : ℚ) (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6059_0_0v (by simp) n6059_0_0t3
private theorem n6059_0_0j5 : SpanFeatureComponent (atomOwner ⟨6059,by decide⟩) 129 (⟨91950559,141557760,by decide,by decide⟩ : ℚ) (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6059_0_0v (by simp) n6059_0_0t5
private theorem n6059_0_0j6 : SpanFeatureComponent (atomOwner ⟨6059,by decide⟩) 129 (⟨91950559,141557760,by decide,by decide⟩ : ℚ) (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6059_0_0v (fun _ => activeSpan129) n6059_0_0t6
private theorem n6059_0_0j7 : SpanFeatureComponent (atomOwner ⟨6059,by decide⟩) 129 (⟨91950559,141557760,by decide,by decide⟩ : ℚ) (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6059_0_0v (by simp) n6059_0_0t7
private theorem n6059_0_0j8 : SpanFeatureComponent (atomOwner ⟨6059,by decide⟩) 129 (⟨91950559,141557760,by decide,by decide⟩ : ℚ) (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6059_0_0v (by simp) n6059_0_0t8
private theorem n6059_0_0j9 : SpanFeatureComponent (atomOwner ⟨6059,by decide⟩) 129 (⟨91950559,141557760,by decide,by decide⟩ : ℚ) (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6059_0_0v (by simp) n6059_0_0t9
private theorem n6059_0_0j4 : SpanFeatureComponent (atomOwner ⟨6059,by decide⟩) 129 (⟨91950559,141557760,by decide,by decide⟩ : ℚ) (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6059_valid endpointValue6060_valid endpointPass6059_4
private theorem n6059_0_0j10 : SpanFeatureComponent (atomOwner ⟨6059,by decide⟩) 129 (⟨91950559,141557760,by decide,by decide⟩ : ℚ) (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6059_valid endpointValue6060_valid endpointPass6059_10
theorem atomReplay6059 : Numerics.SpanFeatureBounds (atomOwner ⟨6059,by decide⟩) (atomSpan ⟨6059,by decide⟩) (atomLeft ⟨6059,by decide⟩) (atomRight ⟨6059,by decide⟩) := by
  have hs : atomSpan ⟨6059,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6059,by decide⟩ = (⟨91950559,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6059,by decide⟩ = (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6059_0_0j0
  · exact n6059_0_0j1
  · exact n6059_0_0j2
  · exact n6059_0_0j3
  · exact n6059_0_0j4
  · exact n6059_0_0j5
  · exact n6059_0_0j6
  · exact n6059_0_0j7
  · exact n6059_0_0j8
  · exact n6059_0_0j9
  · exact n6059_0_0j10
private theorem n6060_0_0j0 : SpanFeatureComponent (atomOwner ⟨6060,by decide⟩) 129 (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) (⟨136225479,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6060_0_0v (by simp) n6060_0_0t0
private theorem n6060_0_0j1 : SpanFeatureComponent (atomOwner ⟨6060,by decide⟩) 129 (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) (⟨136225479,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6060_0_0v (by simp) n6060_0_0t1
private theorem n6060_0_0j2 : SpanFeatureComponent (atomOwner ⟨6060,by decide⟩) 129 (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) (⟨136225479,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6060_0_0v (by simp) n6060_0_0t2
private theorem n6060_0_0j3 : SpanFeatureComponent (atomOwner ⟨6060,by decide⟩) 129 (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) (⟨136225479,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6060_0_0v (by simp) n6060_0_0t3
private theorem n6060_0_0j5 : SpanFeatureComponent (atomOwner ⟨6060,by decide⟩) 129 (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) (⟨136225479,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6060_0_0v (by simp) n6060_0_0t5
private theorem n6060_0_0j6 : SpanFeatureComponent (atomOwner ⟨6060,by decide⟩) 129 (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) (⟨136225479,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6060_0_0v (fun _ => activeSpan129) n6060_0_0t6
private theorem n6060_0_0j7 : SpanFeatureComponent (atomOwner ⟨6060,by decide⟩) 129 (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) (⟨136225479,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6060_0_0v (by simp) n6060_0_0t7
private theorem n6060_0_0j8 : SpanFeatureComponent (atomOwner ⟨6060,by decide⟩) 129 (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) (⟨136225479,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6060_0_0v (by simp) n6060_0_0t8
private theorem n6060_0_0j9 : SpanFeatureComponent (atomOwner ⟨6060,by decide⟩) 129 (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) (⟨136225479,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6060_0_0v (by simp) n6060_0_0t9
private theorem n6060_0_0j4 : SpanFeatureComponent (atomOwner ⟨6060,by decide⟩) 129 (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) (⟨136225479,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6060_valid endpointValue6061_valid endpointPass6060_4
private theorem n6060_0_0j10 : SpanFeatureComponent (atomOwner ⟨6060,by decide⟩) 129 (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) (⟨136225479,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6060_valid endpointValue6061_valid endpointPass6060_10
theorem atomReplay6060 : Numerics.SpanFeatureBounds (atomOwner ⟨6060,by decide⟩) (atomSpan ⟨6060,by decide⟩) (atomLeft ⟨6060,by decide⟩) (atomRight ⟨6060,by decide⟩) := by
  have hs : atomSpan ⟨6060,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6060,by decide⟩ = (⟨29424441907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6060,by decide⟩ = (⟨136225479,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6060_0_0j0
  · exact n6060_0_0j1
  · exact n6060_0_0j2
  · exact n6060_0_0j3
  · exact n6060_0_0j4
  · exact n6060_0_0j5
  · exact n6060_0_0j6
  · exact n6060_0_0j7
  · exact n6060_0_0j8
  · exact n6060_0_0j9
  · exact n6060_0_0j10
private theorem n6061_0_0j0 : SpanFeatureComponent (atomOwner ⟨6061,by decide⟩) 129 (⟨136225479,209715200,by decide,by decide⟩ : ℚ) (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6061_0_0v (by simp) n6061_0_0t0
private theorem n6061_0_0j1 : SpanFeatureComponent (atomOwner ⟨6061,by decide⟩) 129 (⟨136225479,209715200,by decide,by decide⟩ : ℚ) (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6061_0_0v (by simp) n6061_0_0t1
private theorem n6061_0_0j2 : SpanFeatureComponent (atomOwner ⟨6061,by decide⟩) 129 (⟨136225479,209715200,by decide,by decide⟩ : ℚ) (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6061_0_0v (by simp) n6061_0_0t2
private theorem n6061_0_0j3 : SpanFeatureComponent (atomOwner ⟨6061,by decide⟩) 129 (⟨136225479,209715200,by decide,by decide⟩ : ℚ) (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6061_0_0v (by simp) n6061_0_0t3
private theorem n6061_0_0j5 : SpanFeatureComponent (atomOwner ⟨6061,by decide⟩) 129 (⟨136225479,209715200,by decide,by decide⟩ : ℚ) (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6061_0_0v (by simp) n6061_0_0t5
private theorem n6061_0_0j6 : SpanFeatureComponent (atomOwner ⟨6061,by decide⟩) 129 (⟨136225479,209715200,by decide,by decide⟩ : ℚ) (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6061_0_0v (fun _ => activeSpan129) n6061_0_0t6
private theorem n6061_0_0j7 : SpanFeatureComponent (atomOwner ⟨6061,by decide⟩) 129 (⟨136225479,209715200,by decide,by decide⟩ : ℚ) (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6061_0_0v (by simp) n6061_0_0t7
private theorem n6061_0_0j8 : SpanFeatureComponent (atomOwner ⟨6061,by decide⟩) 129 (⟨136225479,209715200,by decide,by decide⟩ : ℚ) (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6061_0_0v (by simp) n6061_0_0t8
private theorem n6061_0_0j9 : SpanFeatureComponent (atomOwner ⟨6061,by decide⟩) 129 (⟨136225479,209715200,by decide,by decide⟩ : ℚ) (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6061_0_0v (by simp) n6061_0_0t9
private theorem n6061_0_0j4 : SpanFeatureComponent (atomOwner ⟨6061,by decide⟩) 129 (⟨136225479,209715200,by decide,by decide⟩ : ℚ) (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6061_valid endpointValue6062_valid endpointPass6061_4
private theorem n6061_0_0j10 : SpanFeatureComponent (atomOwner ⟨6061,by decide⟩) 129 (⟨136225479,209715200,by decide,by decide⟩ : ℚ) (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6061_valid endpointValue6062_valid endpointPass6061_10
theorem atomReplay6061 : Numerics.SpanFeatureBounds (atomOwner ⟨6061,by decide⟩) (atomSpan ⟨6061,by decide⟩) (atomLeft ⟨6061,by decide⟩) (atomRight ⟨6061,by decide⟩) := by
  have hs : atomSpan ⟨6061,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6061,by decide⟩ = (⟨136225479,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6061,by decide⟩ = (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6061_0_0j0
  · exact n6061_0_0j1
  · exact n6061_0_0j2
  · exact n6061_0_0j3
  · exact n6061_0_0j4
  · exact n6061_0_0j5
  · exact n6061_0_0j6
  · exact n6061_0_0j7
  · exact n6061_0_0j8
  · exact n6061_0_0j9
  · exact n6061_0_0j10
private theorem n6062_0_0j0 : SpanFeatureComponent (atomOwner ⟨6062,by decide⟩) 129 (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) (⟨57471137,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6062_0_0v (by simp) n6062_0_0t0
private theorem n6062_0_0j1 : SpanFeatureComponent (atomOwner ⟨6062,by decide⟩) 129 (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) (⟨57471137,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6062_0_0v (by simp) n6062_0_0t1
private theorem n6062_0_0j2 : SpanFeatureComponent (atomOwner ⟨6062,by decide⟩) 129 (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) (⟨57471137,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6062_0_0v (by simp) n6062_0_0t2
private theorem n6062_0_0j3 : SpanFeatureComponent (atomOwner ⟨6062,by decide⟩) 129 (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) (⟨57471137,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6062_0_0v (by simp) n6062_0_0t3
private theorem n6062_0_0j5 : SpanFeatureComponent (atomOwner ⟨6062,by decide⟩) 129 (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) (⟨57471137,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6062_0_0v (by simp) n6062_0_0t5
private theorem n6062_0_0j6 : SpanFeatureComponent (atomOwner ⟨6062,by decide⟩) 129 (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) (⟨57471137,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6062_0_0v (fun _ => activeSpan129) n6062_0_0t6
private theorem n6062_0_0j7 : SpanFeatureComponent (atomOwner ⟨6062,by decide⟩) 129 (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) (⟨57471137,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6062_0_0v (by simp) n6062_0_0t7
private theorem n6062_0_0j8 : SpanFeatureComponent (atomOwner ⟨6062,by decide⟩) 129 (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) (⟨57471137,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6062_0_0v (by simp) n6062_0_0t8
private theorem n6062_0_0j9 : SpanFeatureComponent (atomOwner ⟨6062,by decide⟩) 129 (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) (⟨57471137,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6062_0_0v (by simp) n6062_0_0t9
private theorem n6062_0_0j4 : SpanFeatureComponent (atomOwner ⟨6062,by decide⟩) 129 (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) (⟨57471137,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6062_valid endpointValue6063_valid endpointPass6062_4
private theorem n6062_0_0j10 : SpanFeatureComponent (atomOwner ⟨6062,by decide⟩) 129 (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) (⟨57471137,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6062_valid endpointValue6063_valid endpointPass6062_10
theorem atomReplay6062 : Numerics.SpanFeatureBounds (atomOwner ⟨6062,by decide⟩) (atomSpan ⟨6062,by decide⟩) (atomLeft ⟨6062,by decide⟩) (atomRight ⟨6062,by decide⟩) := by
  have hs : atomSpan ⟨6062,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6062,by decide⟩ = (⟨5884992709,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6062,by decide⟩ = (⟨57471137,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6062_0_0j0
  · exact n6062_0_0j1
  · exact n6062_0_0j2
  · exact n6062_0_0j3
  · exact n6062_0_0j4
  · exact n6062_0_0j5
  · exact n6062_0_0j6
  · exact n6062_0_0j7
  · exact n6062_0_0j8
  · exact n6062_0_0j9
  · exact n6062_0_0j10
private theorem n6063_0_0j0 : SpanFeatureComponent (atomOwner ⟨6063,by decide⟩) 129 (⟨57471137,88473600,by decide,by decide⟩ : ℚ) (⟨217966513,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6063_0_0v (by simp) n6063_0_0t0
private theorem n6063_0_0j1 : SpanFeatureComponent (atomOwner ⟨6063,by decide⟩) 129 (⟨57471137,88473600,by decide,by decide⟩ : ℚ) (⟨217966513,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6063_0_0v (by simp) n6063_0_0t1
private theorem n6063_0_0j2 : SpanFeatureComponent (atomOwner ⟨6063,by decide⟩) 129 (⟨57471137,88473600,by decide,by decide⟩ : ℚ) (⟨217966513,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6063_0_0v (by simp) n6063_0_0t2
private theorem n6063_0_0j3 : SpanFeatureComponent (atomOwner ⟨6063,by decide⟩) 129 (⟨57471137,88473600,by decide,by decide⟩ : ℚ) (⟨217966513,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6063_0_0v (by simp) n6063_0_0t3
private theorem n6063_0_0j5 : SpanFeatureComponent (atomOwner ⟨6063,by decide⟩) 129 (⟨57471137,88473600,by decide,by decide⟩ : ℚ) (⟨217966513,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6063_0_0v (by simp) n6063_0_0t5
private theorem n6063_0_0j6 : SpanFeatureComponent (atomOwner ⟨6063,by decide⟩) 129 (⟨57471137,88473600,by decide,by decide⟩ : ℚ) (⟨217966513,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6063_0_0v (fun _ => activeSpan129) n6063_0_0t6
private theorem n6063_0_0j7 : SpanFeatureComponent (atomOwner ⟨6063,by decide⟩) 129 (⟨57471137,88473600,by decide,by decide⟩ : ℚ) (⟨217966513,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6063_0_0v (by simp) n6063_0_0t7
private theorem n6063_0_0j8 : SpanFeatureComponent (atomOwner ⟨6063,by decide⟩) 129 (⟨57471137,88473600,by decide,by decide⟩ : ℚ) (⟨217966513,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6063_0_0v (by simp) n6063_0_0t8
private theorem n6063_0_0j9 : SpanFeatureComponent (atomOwner ⟨6063,by decide⟩) 129 (⟨57471137,88473600,by decide,by decide⟩ : ℚ) (⟨217966513,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6063_0_0v (by simp) n6063_0_0t9
private theorem n6063_0_0j4 : SpanFeatureComponent (atomOwner ⟨6063,by decide⟩) 129 (⟨57471137,88473600,by decide,by decide⟩ : ℚ) (⟨217966513,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6063_valid endpointValue6064_valid endpointPass6063_4
private theorem n6063_0_0j10 : SpanFeatureComponent (atomOwner ⟨6063,by decide⟩) 129 (⟨57471137,88473600,by decide,by decide⟩ : ℚ) (⟨217966513,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6063_valid endpointValue6064_valid endpointPass6063_10
theorem atomReplay6063 : Numerics.SpanFeatureBounds (atomOwner ⟨6063,by decide⟩) (atomSpan ⟨6063,by decide⟩) (atomLeft ⟨6063,by decide⟩) (atomRight ⟨6063,by decide⟩) := by
  have hs : atomSpan ⟨6063,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6063,by decide⟩ = (⟨57471137,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6063,by decide⟩ = (⟨217966513,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6063_0_0j0
  · exact n6063_0_0j1
  · exact n6063_0_0j2
  · exact n6063_0_0j3
  · exact n6063_0_0j4
  · exact n6063_0_0j5
  · exact n6063_0_0j6
  · exact n6063_0_0j7
  · exact n6063_0_0j8
  · exact n6063_0_0j9
  · exact n6063_0_0j10
private theorem n6064_0_0j0 : SpanFeatureComponent (atomOwner ⟨6064,by decide⟩) 129 (⟨217966513,335544320,by decide,by decide⟩ : ℚ) (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6064_0_0v (by simp) n6064_0_0t0
private theorem n6064_0_0j1 : SpanFeatureComponent (atomOwner ⟨6064,by decide⟩) 129 (⟨217966513,335544320,by decide,by decide⟩ : ℚ) (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6064_0_0v (by simp) n6064_0_0t1
private theorem n6064_0_0j2 : SpanFeatureComponent (atomOwner ⟨6064,by decide⟩) 129 (⟨217966513,335544320,by decide,by decide⟩ : ℚ) (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6064_0_0v (by simp) n6064_0_0t2
private theorem n6064_0_0j3 : SpanFeatureComponent (atomOwner ⟨6064,by decide⟩) 129 (⟨217966513,335544320,by decide,by decide⟩ : ℚ) (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6064_0_0v (by simp) n6064_0_0t3
private theorem n6064_0_0j5 : SpanFeatureComponent (atomOwner ⟨6064,by decide⟩) 129 (⟨217966513,335544320,by decide,by decide⟩ : ℚ) (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6064_0_0v (by simp) n6064_0_0t5
private theorem n6064_0_0j6 : SpanFeatureComponent (atomOwner ⟨6064,by decide⟩) 129 (⟨217966513,335544320,by decide,by decide⟩ : ℚ) (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6064_0_0v (fun _ => activeSpan129) n6064_0_0t6
private theorem n6064_0_0j7 : SpanFeatureComponent (atomOwner ⟨6064,by decide⟩) 129 (⟨217966513,335544320,by decide,by decide⟩ : ℚ) (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6064_0_0v (by simp) n6064_0_0t7
private theorem n6064_0_0j8 : SpanFeatureComponent (atomOwner ⟨6064,by decide⟩) 129 (⟨217966513,335544320,by decide,by decide⟩ : ℚ) (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6064_0_0v (by simp) n6064_0_0t8
private theorem n6064_0_0j9 : SpanFeatureComponent (atomOwner ⟨6064,by decide⟩) 129 (⟨217966513,335544320,by decide,by decide⟩ : ℚ) (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6064_0_0v (by simp) n6064_0_0t9
private theorem n6064_0_0j4 : SpanFeatureComponent (atomOwner ⟨6064,by decide⟩) 129 (⟨217966513,335544320,by decide,by decide⟩ : ℚ) (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6064_valid endpointValue6065_valid endpointPass6064_4
private theorem n6064_0_0j10 : SpanFeatureComponent (atomOwner ⟨6064,by decide⟩) 129 (⟨217966513,335544320,by decide,by decide⟩ : ℚ) (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6064_valid endpointValue6065_valid endpointPass6064_10
theorem atomReplay6064 : Numerics.SpanFeatureBounds (atomOwner ⟨6064,by decide⟩) (atomSpan ⟨6064,by decide⟩) (atomLeft ⟨6064,by decide⟩) (atomRight ⟨6064,by decide⟩) := by
  have hs : atomSpan ⟨6064,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6064,by decide⟩ = (⟨217966513,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6064,by decide⟩ = (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6064_0_0j0
  · exact n6064_0_0j1
  · exact n6064_0_0j2
  · exact n6064_0_0j3
  · exact n6064_0_0j4
  · exact n6064_0_0j5
  · exact n6064_0_0j6
  · exact n6064_0_0j7
  · exact n6064_0_0j8
  · exact n6064_0_0j9
  · exact n6064_0_0j10
private theorem n6065_0_0j0 : SpanFeatureComponent (atomOwner ⟨6065,by decide⟩) 129 (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6065_0_0v (by simp) n6065_0_0t0
private theorem n6065_0_0j1 : SpanFeatureComponent (atomOwner ⟨6065,by decide⟩) 129 (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6065_0_0v (by simp) n6065_0_0t1
private theorem n6065_0_0j2 : SpanFeatureComponent (atomOwner ⟨6065,by decide⟩) 129 (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6065_0_0v (by simp) n6065_0_0t2
private theorem n6065_0_0j3 : SpanFeatureComponent (atomOwner ⟨6065,by decide⟩) 129 (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6065_0_0v (by simp) n6065_0_0t3
private theorem n6065_0_0j5 : SpanFeatureComponent (atomOwner ⟨6065,by decide⟩) 129 (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6065_0_0v (by simp) n6065_0_0t5
private theorem n6065_0_0j6 : SpanFeatureComponent (atomOwner ⟨6065,by decide⟩) 129 (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6065_0_0v (fun _ => activeSpan129) n6065_0_0t6
private theorem n6065_0_0j7 : SpanFeatureComponent (atomOwner ⟨6065,by decide⟩) 129 (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6065_0_0v (by simp) n6065_0_0t7
private theorem n6065_0_0j8 : SpanFeatureComponent (atomOwner ⟨6065,by decide⟩) 129 (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6065_0_0v (by simp) n6065_0_0t8
private theorem n6065_0_0j9 : SpanFeatureComponent (atomOwner ⟨6065,by decide⟩) 129 (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6065_0_0v (by simp) n6065_0_0t9
private theorem n6065_0_0j4 : SpanFeatureComponent (atomOwner ⟨6065,by decide⟩) 129 (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6065_valid endpointValue6066_valid endpointPass6065_4
private theorem n6065_0_0j10 : SpanFeatureComponent (atomOwner ⟨6065,by decide⟩) 129 (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6065_valid endpointValue6066_valid endpointPass6065_10
theorem atomReplay6065 : Numerics.SpanFeatureBounds (atomOwner ⟨6065,by decide⟩) (atomSpan ⟨6065,by decide⟩) (atomLeft ⟨6065,by decide⟩) (atomRight ⟨6065,by decide⟩) := by
  have hs : atomSpan ⟨6065,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6065,by decide⟩ = (⟨3678216859,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6065,by decide⟩ = (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6065_0_0j0
  · exact n6065_0_0j1
  · exact n6065_0_0j2
  · exact n6065_0_0j3
  · exact n6065_0_0j4
  · exact n6065_0_0j5
  · exact n6065_0_0j6
  · exact n6065_0_0j7
  · exact n6065_0_0j8
  · exact n6065_0_0j9
  · exact n6065_0_0j10
private theorem n6066_0_0j0 : SpanFeatureComponent (atomOwner ⟨6066,by decide⟩) 129 (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) (⟨681163,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6066_0_0v (by simp) n6066_0_0t0
private theorem n6066_0_0j1 : SpanFeatureComponent (atomOwner ⟨6066,by decide⟩) 129 (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) (⟨681163,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6066_0_0v (by simp) n6066_0_0t1
private theorem n6066_0_0j2 : SpanFeatureComponent (atomOwner ⟨6066,by decide⟩) 129 (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) (⟨681163,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6066_0_0v (by simp) n6066_0_0t2
private theorem n6066_0_0j3 : SpanFeatureComponent (atomOwner ⟨6066,by decide⟩) 129 (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) (⟨681163,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6066_0_0v (by simp) n6066_0_0t3
private theorem n6066_0_0j5 : SpanFeatureComponent (atomOwner ⟨6066,by decide⟩) 129 (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) (⟨681163,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6066_0_0v (by simp) n6066_0_0t5
private theorem n6066_0_0j6 : SpanFeatureComponent (atomOwner ⟨6066,by decide⟩) 129 (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) (⟨681163,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6066_0_0v (fun _ => activeSpan129) n6066_0_0t6
private theorem n6066_0_0j7 : SpanFeatureComponent (atomOwner ⟨6066,by decide⟩) 129 (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) (⟨681163,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6066_0_0v (by simp) n6066_0_0t7
private theorem n6066_0_0j8 : SpanFeatureComponent (atomOwner ⟨6066,by decide⟩) 129 (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) (⟨681163,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6066_0_0v (by simp) n6066_0_0t8
private theorem n6066_0_0j9 : SpanFeatureComponent (atomOwner ⟨6066,by decide⟩) 129 (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) (⟨681163,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6066_0_0v (by simp) n6066_0_0t9
private theorem n6066_0_0j4 : SpanFeatureComponent (atomOwner ⟨6066,by decide⟩) 129 (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) (⟨681163,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6066_valid endpointValue6067_valid endpointPass6066_4
private theorem n6066_0_0j10 : SpanFeatureComponent (atomOwner ⟨6066,by decide⟩) 129 (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) (⟨681163,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6066_valid endpointValue6067_valid endpointPass6066_10
theorem atomReplay6066 : Numerics.SpanFeatureBounds (atomOwner ⟨6066,by decide⟩) (atomSpan ⟨6066,by decide⟩) (atomLeft ⟨6066,by decide⟩) (atomRight ⟨6066,by decide⟩) := by
  have hs : atomSpan ⟨6066,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6066,by decide⟩ = (⟨29425988989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6066,by decide⟩ = (⟨681163,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6066_0_0j0
  · exact n6066_0_0j1
  · exact n6066_0_0j2
  · exact n6066_0_0j3
  · exact n6066_0_0j4
  · exact n6066_0_0j5
  · exact n6066_0_0j6
  · exact n6066_0_0j7
  · exact n6066_0_0j8
  · exact n6066_0_0j9
  · exact n6066_0_0j10
private theorem n6067_0_0j0 : SpanFeatureComponent (atomOwner ⟨6067,by decide⟩) 129 (⟨681163,1048576,by decide,by decide⟩ : ℚ) (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6067_0_0v (by simp) n6067_0_0t0
private theorem n6067_0_0j1 : SpanFeatureComponent (atomOwner ⟨6067,by decide⟩) 129 (⟨681163,1048576,by decide,by decide⟩ : ℚ) (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6067_0_0v (by simp) n6067_0_0t1
private theorem n6067_0_0j2 : SpanFeatureComponent (atomOwner ⟨6067,by decide⟩) 129 (⟨681163,1048576,by decide,by decide⟩ : ℚ) (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6067_0_0v (by simp) n6067_0_0t2
private theorem n6067_0_0j3 : SpanFeatureComponent (atomOwner ⟨6067,by decide⟩) 129 (⟨681163,1048576,by decide,by decide⟩ : ℚ) (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6067_0_0v (by simp) n6067_0_0t3
private theorem n6067_0_0j5 : SpanFeatureComponent (atomOwner ⟨6067,by decide⟩) 129 (⟨681163,1048576,by decide,by decide⟩ : ℚ) (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6067_0_0v (by simp) n6067_0_0t5
private theorem n6067_0_0j6 : SpanFeatureComponent (atomOwner ⟨6067,by decide⟩) 129 (⟨681163,1048576,by decide,by decide⟩ : ℚ) (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6067_0_0v (fun _ => activeSpan129) n6067_0_0t6
private theorem n6067_0_0j7 : SpanFeatureComponent (atomOwner ⟨6067,by decide⟩) 129 (⟨681163,1048576,by decide,by decide⟩ : ℚ) (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6067_0_0v (by simp) n6067_0_0t7
private theorem n6067_0_0j8 : SpanFeatureComponent (atomOwner ⟨6067,by decide⟩) 129 (⟨681163,1048576,by decide,by decide⟩ : ℚ) (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6067_0_0v (by simp) n6067_0_0t8
private theorem n6067_0_0j9 : SpanFeatureComponent (atomOwner ⟨6067,by decide⟩) 129 (⟨681163,1048576,by decide,by decide⟩ : ℚ) (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6067_0_0v (by simp) n6067_0_0t9
private theorem n6067_0_0j4 : SpanFeatureComponent (atomOwner ⟨6067,by decide⟩) 129 (⟨681163,1048576,by decide,by decide⟩ : ℚ) (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6067_valid endpointValue6068_valid endpointPass6067_4
private theorem n6067_0_0j10 : SpanFeatureComponent (atomOwner ⟨6067,by decide⟩) 129 (⟨681163,1048576,by decide,by decide⟩ : ℚ) (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6067_valid endpointValue6068_valid endpointPass6067_10
theorem atomReplay6067 : Numerics.SpanFeatureBounds (atomOwner ⟨6067,by decide⟩) (atomSpan ⟨6067,by decide⟩) (atomLeft ⟨6067,by decide⟩) (atomRight ⟨6067,by decide⟩) := by
  have hs : atomSpan ⟨6067,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6067,by decide⟩ = (⟨681163,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6067,by decide⟩ = (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6067_0_0j0
  · exact n6067_0_0j1
  · exact n6067_0_0j2
  · exact n6067_0_0j3
  · exact n6067_0_0j4
  · exact n6067_0_0j5
  · exact n6067_0_0j6
  · exact n6067_0_0j7
  · exact n6067_0_0j8
  · exact n6067_0_0j9
  · exact n6067_0_0j10
private theorem n6068_0_0j0 : SpanFeatureComponent (atomOwner ⟨6068,by decide⟩) 129 (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6068_0_0v (by simp) n6068_0_0t0
private theorem n6068_0_0j1 : SpanFeatureComponent (atomOwner ⟨6068,by decide⟩) 129 (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6068_0_0v (by simp) n6068_0_0t1
private theorem n6068_0_0j2 : SpanFeatureComponent (atomOwner ⟨6068,by decide⟩) 129 (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6068_0_0v (by simp) n6068_0_0t2
private theorem n6068_0_0j3 : SpanFeatureComponent (atomOwner ⟨6068,by decide⟩) 129 (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6068_0_0v (by simp) n6068_0_0t3
private theorem n6068_0_0j5 : SpanFeatureComponent (atomOwner ⟨6068,by decide⟩) 129 (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6068_0_0v (by simp) n6068_0_0t5
private theorem n6068_0_0j6 : SpanFeatureComponent (atomOwner ⟨6068,by decide⟩) 129 (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6068_0_0v (fun _ => activeSpan129) n6068_0_0t6
private theorem n6068_0_0j7 : SpanFeatureComponent (atomOwner ⟨6068,by decide⟩) 129 (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6068_0_0v (by simp) n6068_0_0t7
private theorem n6068_0_0j8 : SpanFeatureComponent (atomOwner ⟨6068,by decide⟩) 129 (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6068_0_0v (by simp) n6068_0_0t8
private theorem n6068_0_0j9 : SpanFeatureComponent (atomOwner ⟨6068,by decide⟩) 129 (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6068_0_0v (by simp) n6068_0_0t9
private theorem n6068_0_0j4 : SpanFeatureComponent (atomOwner ⟨6068,by decide⟩) 129 (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6068_valid endpointValue6069_valid endpointPass6068_4
private theorem n6068_0_0j10 : SpanFeatureComponent (atomOwner ⟨6068,by decide⟩) 129 (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6068_valid endpointValue6069_valid endpointPass6068_10
theorem atomReplay6068 : Numerics.SpanFeatureBounds (atomOwner ⟨6068,by decide⟩) (atomSpan ⟨6068,by decide⟩) (atomLeft ⟨6068,by decide⟩) (atomRight ⟨6068,by decide⟩) := by
  have hs : atomSpan ⟨6068,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6068,by decide⟩ = (⟨29426492699,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6068,by decide⟩ = (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6068_0_0j0
  · exact n6068_0_0j1
  · exact n6068_0_0j2
  · exact n6068_0_0j3
  · exact n6068_0_0j4
  · exact n6068_0_0j5
  · exact n6068_0_0j6
  · exact n6068_0_0j7
  · exact n6068_0_0j8
  · exact n6068_0_0j9
  · exact n6068_0_0j10
private theorem n6069_0_0j0 : SpanFeatureComponent (atomOwner ⟨6069,by decide⟩) 129 (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6069_0_0v (by simp) n6069_0_0t0
private theorem n6069_0_0j1 : SpanFeatureComponent (atomOwner ⟨6069,by decide⟩) 129 (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6069_0_0v (by simp) n6069_0_0t1
private theorem n6069_0_0j2 : SpanFeatureComponent (atomOwner ⟨6069,by decide⟩) 129 (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6069_0_0v (by simp) n6069_0_0t2
private theorem n6069_0_0j3 : SpanFeatureComponent (atomOwner ⟨6069,by decide⟩) 129 (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6069_0_0v (by simp) n6069_0_0t3
private theorem n6069_0_0j5 : SpanFeatureComponent (atomOwner ⟨6069,by decide⟩) 129 (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6069_0_0v (by simp) n6069_0_0t5
private theorem n6069_0_0j6 : SpanFeatureComponent (atomOwner ⟨6069,by decide⟩) 129 (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6069_0_0v (fun _ => activeSpan129) n6069_0_0t6
private theorem n6069_0_0j7 : SpanFeatureComponent (atomOwner ⟨6069,by decide⟩) 129 (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6069_0_0v (by simp) n6069_0_0t7
private theorem n6069_0_0j8 : SpanFeatureComponent (atomOwner ⟨6069,by decide⟩) 129 (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6069_0_0v (by simp) n6069_0_0t8
private theorem n6069_0_0j9 : SpanFeatureComponent (atomOwner ⟨6069,by decide⟩) 129 (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6069_0_0v (by simp) n6069_0_0t9
private theorem n6069_0_0j4 : SpanFeatureComponent (atomOwner ⟨6069,by decide⟩) 129 (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6069_valid endpointValue6070_valid endpointPass6069_4
private theorem n6069_0_0j10 : SpanFeatureComponent (atomOwner ⟨6069,by decide⟩) 129 (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6069_valid endpointValue6070_valid endpointPass6069_10
theorem atomReplay6069 : Numerics.SpanFeatureBounds (atomOwner ⟨6069,by decide⟩) (atomSpan ⟨6069,by decide⟩) (atomLeft ⟨6069,by decide⟩) (atomRight ⟨6069,by decide⟩) := by
  have hs : atomSpan ⟨6069,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6069,by decide⟩ = (⟨735668557,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6069,by decide⟩ = (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6069_0_0j0
  · exact n6069_0_0j1
  · exact n6069_0_0j2
  · exact n6069_0_0j3
  · exact n6069_0_0j4
  · exact n6069_0_0j5
  · exact n6069_0_0j6
  · exact n6069_0_0j7
  · exact n6069_0_0j8
  · exact n6069_0_0j9
  · exact n6069_0_0j10
private theorem n6070_0_0j0 : SpanFeatureComponent (atomOwner ⟨6070,by decide⟩) 129 (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) (⟨877,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6070_0_0v (by simp) n6070_0_0t0
private theorem n6070_0_0j1 : SpanFeatureComponent (atomOwner ⟨6070,by decide⟩) 129 (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) (⟨877,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6070_0_0v (by simp) n6070_0_0t1
private theorem n6070_0_0j2 : SpanFeatureComponent (atomOwner ⟨6070,by decide⟩) 129 (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) (⟨877,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6070_0_0v (by simp) n6070_0_0t2
private theorem n6070_0_0j3 : SpanFeatureComponent (atomOwner ⟨6070,by decide⟩) 129 (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) (⟨877,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6070_0_0v (by simp) n6070_0_0t3
private theorem n6070_0_0j5 : SpanFeatureComponent (atomOwner ⟨6070,by decide⟩) 129 (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) (⟨877,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6070_0_0v (by simp) n6070_0_0t5
private theorem n6070_0_0j6 : SpanFeatureComponent (atomOwner ⟨6070,by decide⟩) 129 (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) (⟨877,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6070_0_0v (fun _ => activeSpan129) n6070_0_0t6
private theorem n6070_0_0j7 : SpanFeatureComponent (atomOwner ⟨6070,by decide⟩) 129 (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) (⟨877,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6070_0_0v (by simp) n6070_0_0t7
private theorem n6070_0_0j8 : SpanFeatureComponent (atomOwner ⟨6070,by decide⟩) 129 (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) (⟨877,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6070_0_0v (by simp) n6070_0_0t8
private theorem n6070_0_0j9 : SpanFeatureComponent (atomOwner ⟨6070,by decide⟩) 129 (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) (⟨877,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6070_0_0v (by simp) n6070_0_0t9
private theorem n6070_0_0j4 : SpanFeatureComponent (atomOwner ⟨6070,by decide⟩) 129 (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) (⟨877,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6070_valid endpointValue6071_valid endpointPass6070_4
private theorem n6070_0_0j10 : SpanFeatureComponent (atomOwner ⟨6070,by decide⟩) 129 (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) (⟨877,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6070_valid endpointValue6071_valid endpointPass6070_10
theorem atomReplay6070 : Numerics.SpanFeatureBounds (atomOwner ⟨6070,by decide⟩) (atomSpan ⟨6070,by decide⟩) (atomLeft ⟨6070,by decide⟩) (atomRight ⟨6070,by decide⟩) := by
  have hs : atomSpan ⟨6070,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6070,by decide⟩ = (⟨1089888531,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6070,by decide⟩ = (⟨877,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6070_0_0j0
  · exact n6070_0_0j1
  · exact n6070_0_0j2
  · exact n6070_0_0j3
  · exact n6070_0_0j4
  · exact n6070_0_0j5
  · exact n6070_0_0j6
  · exact n6070_0_0j7
  · exact n6070_0_0j8
  · exact n6070_0_0j9
  · exact n6070_0_0j10
private theorem n6071_0_0j0 : SpanFeatureComponent (atomOwner ⟨6071,by decide⟩) 129 (⟨877,1350,by decide,by decide⟩ : ℚ) (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6071_0_0v (by simp) n6071_0_0t0
private theorem n6071_0_0j1 : SpanFeatureComponent (atomOwner ⟨6071,by decide⟩) 129 (⟨877,1350,by decide,by decide⟩ : ℚ) (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6071_0_0v (by simp) n6071_0_0t1
private theorem n6071_0_0j2 : SpanFeatureComponent (atomOwner ⟨6071,by decide⟩) 129 (⟨877,1350,by decide,by decide⟩ : ℚ) (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6071_0_0v (by simp) n6071_0_0t2
private theorem n6071_0_0j3 : SpanFeatureComponent (atomOwner ⟨6071,by decide⟩) 129 (⟨877,1350,by decide,by decide⟩ : ℚ) (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6071_0_0v (by simp) n6071_0_0t3
private theorem n6071_0_0j5 : SpanFeatureComponent (atomOwner ⟨6071,by decide⟩) 129 (⟨877,1350,by decide,by decide⟩ : ℚ) (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6071_0_0v (by simp) n6071_0_0t5
private theorem n6071_0_0j6 : SpanFeatureComponent (atomOwner ⟨6071,by decide⟩) 129 (⟨877,1350,by decide,by decide⟩ : ℚ) (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6071_0_0v (fun _ => activeSpan129) n6071_0_0t6
private theorem n6071_0_0j7 : SpanFeatureComponent (atomOwner ⟨6071,by decide⟩) 129 (⟨877,1350,by decide,by decide⟩ : ℚ) (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6071_0_0v (by simp) n6071_0_0t7
private theorem n6071_0_0j8 : SpanFeatureComponent (atomOwner ⟨6071,by decide⟩) 129 (⟨877,1350,by decide,by decide⟩ : ℚ) (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6071_0_0v (by simp) n6071_0_0t8
private theorem n6071_0_0j9 : SpanFeatureComponent (atomOwner ⟨6071,by decide⟩) 129 (⟨877,1350,by decide,by decide⟩ : ℚ) (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6071_0_0v (by simp) n6071_0_0t9
private theorem n6071_0_0j4 : SpanFeatureComponent (atomOwner ⟨6071,by decide⟩) 129 (⟨877,1350,by decide,by decide⟩ : ℚ) (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6071_valid endpointValue6072_valid endpointPass6071_4
private theorem n6071_0_0j10 : SpanFeatureComponent (atomOwner ⟨6071,by decide⟩) 129 (⟨877,1350,by decide,by decide⟩ : ℚ) (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6071_valid endpointValue6072_valid endpointPass6071_10
theorem atomReplay6071 : Numerics.SpanFeatureBounds (atomOwner ⟨6071,by decide⟩) (atomSpan ⟨6071,by decide⟩) (atomLeft ⟨6071,by decide⟩) (atomRight ⟨6071,by decide⟩) := by
  have hs : atomSpan ⟨6071,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6071,by decide⟩ = (⟨877,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6071,by decide⟩ = (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6071_0_0j0
  · exact n6071_0_0j1
  · exact n6071_0_0j2
  · exact n6071_0_0j3
  · exact n6071_0_0j4
  · exact n6071_0_0j5
  · exact n6071_0_0j6
  · exact n6071_0_0j7
  · exact n6071_0_0j8
  · exact n6071_0_0j9
  · exact n6071_0_0j10
private theorem n6072_0_0j0 : SpanFeatureComponent (atomOwner ⟨6072,by decide⟩) 129 (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) (⟨136239469,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6072_0_0v (by simp) n6072_0_0t0
private theorem n6072_0_0j1 : SpanFeatureComponent (atomOwner ⟨6072,by decide⟩) 129 (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) (⟨136239469,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6072_0_0v (by simp) n6072_0_0t1
private theorem n6072_0_0j2 : SpanFeatureComponent (atomOwner ⟨6072,by decide⟩) 129 (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) (⟨136239469,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6072_0_0v (by simp) n6072_0_0t2
private theorem n6072_0_0j3 : SpanFeatureComponent (atomOwner ⟨6072,by decide⟩) 129 (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) (⟨136239469,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6072_0_0v (by simp) n6072_0_0t3
private theorem n6072_0_0j5 : SpanFeatureComponent (atomOwner ⟨6072,by decide⟩) 129 (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) (⟨136239469,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6072_0_0v (by simp) n6072_0_0t5
private theorem n6072_0_0j6 : SpanFeatureComponent (atomOwner ⟨6072,by decide⟩) 129 (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) (⟨136239469,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6072_0_0v (fun _ => activeSpan129) n6072_0_0t6
private theorem n6072_0_0j7 : SpanFeatureComponent (atomOwner ⟨6072,by decide⟩) 129 (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) (⟨136239469,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6072_0_0v (by simp) n6072_0_0t7
private theorem n6072_0_0j8 : SpanFeatureComponent (atomOwner ⟨6072,by decide⟩) 129 (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) (⟨136239469,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6072_0_0v (by simp) n6072_0_0t8
private theorem n6072_0_0j9 : SpanFeatureComponent (atomOwner ⟨6072,by decide⟩) 129 (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) (⟨136239469,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6072_0_0v (by simp) n6072_0_0t9
private theorem n6072_0_0j4 : SpanFeatureComponent (atomOwner ⟨6072,by decide⟩) 129 (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) (⟨136239469,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6072_valid endpointValue6073_valid endpointPass6072_4
private theorem n6072_0_0j10 : SpanFeatureComponent (atomOwner ⟨6072,by decide⟩) 129 (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) (⟨136239469,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6072_valid endpointValue6073_valid endpointPass6072_10
theorem atomReplay6072 : Numerics.SpanFeatureBounds (atomOwner ⟨6072,by decide⟩) (atomSpan ⟨6072,by decide⟩) (atomLeft ⟨6072,by decide⟩) (atomRight ⟨6072,by decide⟩) := by
  have hs : atomSpan ⟨6072,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6072,by decide⟩ = (⟨5885496371,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6072,by decide⟩ = (⟨136239469,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6072_0_0j0
  · exact n6072_0_0j1
  · exact n6072_0_0j2
  · exact n6072_0_0j3
  · exact n6072_0_0j4
  · exact n6072_0_0j5
  · exact n6072_0_0j6
  · exact n6072_0_0j7
  · exact n6072_0_0j8
  · exact n6072_0_0j9
  · exact n6072_0_0j10
private theorem n6073_0_0j0 : SpanFeatureComponent (atomOwner ⟨6073,by decide⟩) 129 (⟨136239469,209715200,by decide,by decide⟩ : ℚ) (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6073_0_0v (by simp) n6073_0_0t0
private theorem n6073_0_0j1 : SpanFeatureComponent (atomOwner ⟨6073,by decide⟩) 129 (⟨136239469,209715200,by decide,by decide⟩ : ℚ) (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6073_0_0v (by simp) n6073_0_0t1
private theorem n6073_0_0j2 : SpanFeatureComponent (atomOwner ⟨6073,by decide⟩) 129 (⟨136239469,209715200,by decide,by decide⟩ : ℚ) (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6073_0_0v (by simp) n6073_0_0t2
private theorem n6073_0_0j3 : SpanFeatureComponent (atomOwner ⟨6073,by decide⟩) 129 (⟨136239469,209715200,by decide,by decide⟩ : ℚ) (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6073_0_0v (by simp) n6073_0_0t3
private theorem n6073_0_0j5 : SpanFeatureComponent (atomOwner ⟨6073,by decide⟩) 129 (⟨136239469,209715200,by decide,by decide⟩ : ℚ) (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6073_0_0v (by simp) n6073_0_0t5
private theorem n6073_0_0j6 : SpanFeatureComponent (atomOwner ⟨6073,by decide⟩) 129 (⟨136239469,209715200,by decide,by decide⟩ : ℚ) (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6073_0_0v (fun _ => activeSpan129) n6073_0_0t6
private theorem n6073_0_0j7 : SpanFeatureComponent (atomOwner ⟨6073,by decide⟩) 129 (⟨136239469,209715200,by decide,by decide⟩ : ℚ) (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6073_0_0v (by simp) n6073_0_0t7
private theorem n6073_0_0j8 : SpanFeatureComponent (atomOwner ⟨6073,by decide⟩) 129 (⟨136239469,209715200,by decide,by decide⟩ : ℚ) (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6073_0_0v (by simp) n6073_0_0t8
private theorem n6073_0_0j9 : SpanFeatureComponent (atomOwner ⟨6073,by decide⟩) 129 (⟨136239469,209715200,by decide,by decide⟩ : ℚ) (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6073_0_0v (by simp) n6073_0_0t9
private theorem n6073_0_0j4 : SpanFeatureComponent (atomOwner ⟨6073,by decide⟩) 129 (⟨136239469,209715200,by decide,by decide⟩ : ℚ) (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6073_valid endpointValue6074_valid endpointPass6073_4
private theorem n6073_0_0j10 : SpanFeatureComponent (atomOwner ⟨6073,by decide⟩) 129 (⟨136239469,209715200,by decide,by decide⟩ : ℚ) (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6073_valid endpointValue6074_valid endpointPass6073_10
theorem atomReplay6073 : Numerics.SpanFeatureBounds (atomOwner ⟨6073,by decide⟩) (atomSpan ⟨6073,by decide⟩) (atomLeft ⟨6073,by decide⟩) (atomRight ⟨6073,by decide⟩) := by
  have hs : atomSpan ⟨6073,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6073,by decide⟩ = (⟨136239469,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6073,by decide⟩ = (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6073_0_0j0
  · exact n6073_0_0j1
  · exact n6073_0_0j2
  · exact n6073_0_0j3
  · exact n6073_0_0j4
  · exact n6073_0_0j5
  · exact n6073_0_0j6
  · exact n6073_0_0j7
  · exact n6073_0_0j8
  · exact n6073_0_0j9
  · exact n6073_0_0j10
private theorem n6074_0_0j0 : SpanFeatureComponent (atomOwner ⟨6074,by decide⟩) 129 (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) (⟨459815743,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6074_0_0v (by simp) n6074_0_0t0
private theorem n6074_0_0j1 : SpanFeatureComponent (atomOwner ⟨6074,by decide⟩) 129 (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) (⟨459815743,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6074_0_0v (by simp) n6074_0_0t1
private theorem n6074_0_0j2 : SpanFeatureComponent (atomOwner ⟨6074,by decide⟩) 129 (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) (⟨459815743,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6074_0_0v (by simp) n6074_0_0t2
private theorem n6074_0_0j3 : SpanFeatureComponent (atomOwner ⟨6074,by decide⟩) 129 (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) (⟨459815743,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6074_0_0v (by simp) n6074_0_0t3
private theorem n6074_0_0j5 : SpanFeatureComponent (atomOwner ⟨6074,by decide⟩) 129 (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) (⟨459815743,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6074_0_0v (by simp) n6074_0_0t5
private theorem n6074_0_0j6 : SpanFeatureComponent (atomOwner ⟨6074,by decide⟩) 129 (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) (⟨459815743,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6074_0_0v (fun _ => activeSpan129) n6074_0_0t6
private theorem n6074_0_0j7 : SpanFeatureComponent (atomOwner ⟨6074,by decide⟩) 129 (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) (⟨459815743,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6074_0_0v (by simp) n6074_0_0t7
private theorem n6074_0_0j8 : SpanFeatureComponent (atomOwner ⟨6074,by decide⟩) 129 (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) (⟨459815743,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6074_0_0v (by simp) n6074_0_0t8
private theorem n6074_0_0j9 : SpanFeatureComponent (atomOwner ⟨6074,by decide⟩) 129 (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) (⟨459815743,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6074_0_0v (by simp) n6074_0_0t9
private theorem n6074_0_0j4 : SpanFeatureComponent (atomOwner ⟨6074,by decide⟩) 129 (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) (⟨459815743,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6074_valid endpointValue6075_valid endpointPass6074_4
private theorem n6074_0_0j10 : SpanFeatureComponent (atomOwner ⟨6074,by decide⟩) 129 (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) (⟨459815743,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6074_valid endpointValue6075_valid endpointPass6074_10
theorem atomReplay6074 : Numerics.SpanFeatureBounds (atomOwner ⟨6074,by decide⟩) (atomSpan ⟨6074,by decide⟩) (atomLeft ⟨6074,by decide⟩) (atomRight ⟨6074,by decide⟩) := by
  have hs : atomSpan ⟨6074,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6074,by decide⟩ = (⟨5885593441,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6074,by decide⟩ = (⟨459815743,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6074_0_0j0
  · exact n6074_0_0j1
  · exact n6074_0_0j2
  · exact n6074_0_0j3
  · exact n6074_0_0j4
  · exact n6074_0_0j5
  · exact n6074_0_0j6
  · exact n6074_0_0j7
  · exact n6074_0_0j8
  · exact n6074_0_0j9
  · exact n6074_0_0j10
private theorem n6075_0_0j0 : SpanFeatureComponent (atomOwner ⟨6075,by decide⟩) 129 (⟨459815743,707788800,by decide,by decide⟩ : ℚ) (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6075_0_0v (by simp) n6075_0_0t0
private theorem n6075_0_0j1 : SpanFeatureComponent (atomOwner ⟨6075,by decide⟩) 129 (⟨459815743,707788800,by decide,by decide⟩ : ℚ) (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6075_0_0v (by simp) n6075_0_0t1
private theorem n6075_0_0j2 : SpanFeatureComponent (atomOwner ⟨6075,by decide⟩) 129 (⟨459815743,707788800,by decide,by decide⟩ : ℚ) (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6075_0_0v (by simp) n6075_0_0t2
private theorem n6075_0_0j3 : SpanFeatureComponent (atomOwner ⟨6075,by decide⟩) 129 (⟨459815743,707788800,by decide,by decide⟩ : ℚ) (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6075_0_0v (by simp) n6075_0_0t3
private theorem n6075_0_0j5 : SpanFeatureComponent (atomOwner ⟨6075,by decide⟩) 129 (⟨459815743,707788800,by decide,by decide⟩ : ℚ) (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6075_0_0v (by simp) n6075_0_0t5
private theorem n6075_0_0j6 : SpanFeatureComponent (atomOwner ⟨6075,by decide⟩) 129 (⟨459815743,707788800,by decide,by decide⟩ : ℚ) (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6075_0_0v (fun _ => activeSpan129) n6075_0_0t6
private theorem n6075_0_0j7 : SpanFeatureComponent (atomOwner ⟨6075,by decide⟩) 129 (⟨459815743,707788800,by decide,by decide⟩ : ℚ) (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6075_0_0v (by simp) n6075_0_0t7
private theorem n6075_0_0j8 : SpanFeatureComponent (atomOwner ⟨6075,by decide⟩) 129 (⟨459815743,707788800,by decide,by decide⟩ : ℚ) (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6075_0_0v (by simp) n6075_0_0t8
private theorem n6075_0_0j9 : SpanFeatureComponent (atomOwner ⟨6075,by decide⟩) 129 (⟨459815743,707788800,by decide,by decide⟩ : ℚ) (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6075_0_0v (by simp) n6075_0_0t9
private theorem n6075_0_0j4 : SpanFeatureComponent (atomOwner ⟨6075,by decide⟩) 129 (⟨459815743,707788800,by decide,by decide⟩ : ℚ) (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6075_valid endpointValue6076_valid endpointPass6075_4
private theorem n6075_0_0j10 : SpanFeatureComponent (atomOwner ⟨6075,by decide⟩) 129 (⟨459815743,707788800,by decide,by decide⟩ : ℚ) (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6075_valid endpointValue6076_valid endpointPass6075_10
theorem atomReplay6075 : Numerics.SpanFeatureBounds (atomOwner ⟨6075,by decide⟩) (atomSpan ⟨6075,by decide⟩) (atomLeft ⟨6075,by decide⟩) (atomRight ⟨6075,by decide⟩) := by
  have hs : atomSpan ⟨6075,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6075,by decide⟩ = (⟨459815743,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6075,by decide⟩ = (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6075_0_0j0
  · exact n6075_0_0j1
  · exact n6075_0_0j2
  · exact n6075_0_0j3
  · exact n6075_0_0j4
  · exact n6075_0_0j5
  · exact n6075_0_0j6
  · exact n6075_0_0j7
  · exact n6075_0_0j8
  · exact n6075_0_0j9
  · exact n6075_0_0j10
private theorem n6076_0_0j0 : SpanFeatureComponent (atomOwner ⟨6076,by decide⟩) 129 (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6076_0_0v (by simp) n6076_0_0t0
private theorem n6076_0_0j1 : SpanFeatureComponent (atomOwner ⟨6076,by decide⟩) 129 (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6076_0_0v (by simp) n6076_0_0t1
private theorem n6076_0_0j2 : SpanFeatureComponent (atomOwner ⟨6076,by decide⟩) 129 (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6076_0_0v (by simp) n6076_0_0t2
private theorem n6076_0_0j3 : SpanFeatureComponent (atomOwner ⟨6076,by decide⟩) 129 (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6076_0_0v (by simp) n6076_0_0t3
private theorem n6076_0_0j5 : SpanFeatureComponent (atomOwner ⟨6076,by decide⟩) 129 (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6076_0_0v (by simp) n6076_0_0t5
private theorem n6076_0_0j6 : SpanFeatureComponent (atomOwner ⟨6076,by decide⟩) 129 (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6076_0_0v (fun _ => activeSpan129) n6076_0_0t6
private theorem n6076_0_0j7 : SpanFeatureComponent (atomOwner ⟨6076,by decide⟩) 129 (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6076_0_0v (by simp) n6076_0_0t7
private theorem n6076_0_0j8 : SpanFeatureComponent (atomOwner ⟨6076,by decide⟩) 129 (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6076_0_0v (by simp) n6076_0_0t8
private theorem n6076_0_0j9 : SpanFeatureComponent (atomOwner ⟨6076,by decide⟩) 129 (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6076_0_0v (by simp) n6076_0_0t9
private theorem n6076_0_0j4 : SpanFeatureComponent (atomOwner ⟨6076,by decide⟩) 129 (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6076_valid endpointValue6077_valid endpointPass6076_4
private theorem n6076_0_0j10 : SpanFeatureComponent (atomOwner ⟨6076,by decide⟩) 129 (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6076_valid endpointValue6077_valid endpointPass6076_10
theorem atomReplay6076 : Numerics.SpanFeatureBounds (atomOwner ⟨6076,by decide⟩) (atomSpan ⟨6076,by decide⟩) (atomLeft ⟨6076,by decide⟩) (atomRight ⟨6076,by decide⟩) := by
  have hs : atomSpan ⟨6076,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6076,by decide⟩ = (⟨1089942457,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6076,by decide⟩ = (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6076_0_0j0
  · exact n6076_0_0j1
  · exact n6076_0_0j2
  · exact n6076_0_0j3
  · exact n6076_0_0j4
  · exact n6076_0_0j5
  · exact n6076_0_0j6
  · exact n6076_0_0j7
  · exact n6076_0_0j8
  · exact n6076_0_0j9
  · exact n6076_0_0j10
private theorem n6077_0_0j0 : SpanFeatureComponent (atomOwner ⟨6077,by decide⟩) 129 (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6077_0_0v (by simp) n6077_0_0t0
private theorem n6077_0_0j1 : SpanFeatureComponent (atomOwner ⟨6077,by decide⟩) 129 (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6077_0_0v (by simp) n6077_0_0t1
private theorem n6077_0_0j2 : SpanFeatureComponent (atomOwner ⟨6077,by decide⟩) 129 (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6077_0_0v (by simp) n6077_0_0t2
private theorem n6077_0_0j3 : SpanFeatureComponent (atomOwner ⟨6077,by decide⟩) 129 (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6077_0_0v (by simp) n6077_0_0t3
private theorem n6077_0_0j5 : SpanFeatureComponent (atomOwner ⟨6077,by decide⟩) 129 (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6077_0_0v (by simp) n6077_0_0t5
private theorem n6077_0_0j6 : SpanFeatureComponent (atomOwner ⟨6077,by decide⟩) 129 (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6077_0_0v (fun _ => activeSpan129) n6077_0_0t6
private theorem n6077_0_0j7 : SpanFeatureComponent (atomOwner ⟨6077,by decide⟩) 129 (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6077_0_0v (by simp) n6077_0_0t7
private theorem n6077_0_0j8 : SpanFeatureComponent (atomOwner ⟨6077,by decide⟩) 129 (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6077_0_0v (by simp) n6077_0_0t8
private theorem n6077_0_0j9 : SpanFeatureComponent (atomOwner ⟨6077,by decide⟩) 129 (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6077_0_0v (by simp) n6077_0_0t9
private theorem n6077_0_0j4 : SpanFeatureComponent (atomOwner ⟨6077,by decide⟩) 129 (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6077_valid endpointValue6078_valid endpointPass6077_4
private theorem n6077_0_0j10 : SpanFeatureComponent (atomOwner ⟨6077,by decide⟩) 129 (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6077_valid endpointValue6078_valid endpointPass6077_10
theorem atomReplay6077 : Numerics.SpanFeatureBounds (atomOwner ⟨6077,by decide⟩) (atomSpan ⟨6077,by decide⟩) (atomLeft ⟨6077,by decide⟩) (atomRight ⟨6077,by decide⟩) := by
  have hs : atomSpan ⟨6077,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6077,by decide⟩ = (⟨735717089,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6077,by decide⟩ = (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6077_0_0j0
  · exact n6077_0_0j1
  · exact n6077_0_0j2
  · exact n6077_0_0j3
  · exact n6077_0_0j4
  · exact n6077_0_0j5
  · exact n6077_0_0j6
  · exact n6077_0_0j7
  · exact n6077_0_0j8
  · exact n6077_0_0j9
  · exact n6077_0_0j10
private theorem n6078_0_0j0 : SpanFeatureComponent (atomOwner ⟨6078,by decide⟩) 129 (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) (⟨425769,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6078_0_0v (by simp) n6078_0_0t0
private theorem n6078_0_0j1 : SpanFeatureComponent (atomOwner ⟨6078,by decide⟩) 129 (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) (⟨425769,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6078_0_0v (by simp) n6078_0_0t1
private theorem n6078_0_0j2 : SpanFeatureComponent (atomOwner ⟨6078,by decide⟩) 129 (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) (⟨425769,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6078_0_0v (by simp) n6078_0_0t2
private theorem n6078_0_0j3 : SpanFeatureComponent (atomOwner ⟨6078,by decide⟩) 129 (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) (⟨425769,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6078_0_0v (by simp) n6078_0_0t3
private theorem n6078_0_0j5 : SpanFeatureComponent (atomOwner ⟨6078,by decide⟩) 129 (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) (⟨425769,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6078_0_0v (by simp) n6078_0_0t5
private theorem n6078_0_0j6 : SpanFeatureComponent (atomOwner ⟨6078,by decide⟩) 129 (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) (⟨425769,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6078_0_0v (fun _ => activeSpan129) n6078_0_0t6
private theorem n6078_0_0j7 : SpanFeatureComponent (atomOwner ⟨6078,by decide⟩) 129 (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) (⟨425769,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6078_0_0v (by simp) n6078_0_0t7
private theorem n6078_0_0j8 : SpanFeatureComponent (atomOwner ⟨6078,by decide⟩) 129 (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) (⟨425769,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6078_0_0v (by simp) n6078_0_0t8
private theorem n6078_0_0j9 : SpanFeatureComponent (atomOwner ⟨6078,by decide⟩) 129 (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) (⟨425769,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6078_0_0v (by simp) n6078_0_0t9
private theorem n6078_0_0j4 : SpanFeatureComponent (atomOwner ⟨6078,by decide⟩) 129 (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) (⟨425769,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6078_valid endpointValue6079_valid endpointPass6078_4
private theorem n6078_0_0j10 : SpanFeatureComponent (atomOwner ⟨6078,by decide⟩) 129 (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) (⟨425769,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6078_valid endpointValue6079_valid endpointPass6078_10
theorem atomReplay6078 : Numerics.SpanFeatureBounds (atomOwner ⟨6078,by decide⟩) (atomSpan ⟨6078,by decide⟩) (atomLeft ⟨6078,by decide⟩) (atomRight ⟨6078,by decide⟩) := by
  have hs : atomSpan ⟨6078,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6078,by decide⟩ = (⟨29428919209,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6078,by decide⟩ = (⟨425769,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6078_0_0j0
  · exact n6078_0_0j1
  · exact n6078_0_0j2
  · exact n6078_0_0j3
  · exact n6078_0_0j4
  · exact n6078_0_0j5
  · exact n6078_0_0j6
  · exact n6078_0_0j7
  · exact n6078_0_0j8
  · exact n6078_0_0j9
  · exact n6078_0_0j10
private theorem n6079_0_0j0 : SpanFeatureComponent (atomOwner ⟨6079,by decide⟩) 129 (⟨425769,655360,by decide,by decide⟩ : ℚ) (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6079_0_0v (by simp) n6079_0_0t0
private theorem n6079_0_0j1 : SpanFeatureComponent (atomOwner ⟨6079,by decide⟩) 129 (⟨425769,655360,by decide,by decide⟩ : ℚ) (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6079_0_0v (by simp) n6079_0_0t1
private theorem n6079_0_0j2 : SpanFeatureComponent (atomOwner ⟨6079,by decide⟩) 129 (⟨425769,655360,by decide,by decide⟩ : ℚ) (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6079_0_0v (by simp) n6079_0_0t2
private theorem n6079_0_0j3 : SpanFeatureComponent (atomOwner ⟨6079,by decide⟩) 129 (⟨425769,655360,by decide,by decide⟩ : ℚ) (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6079_0_0v (by simp) n6079_0_0t3
private theorem n6079_0_0j5 : SpanFeatureComponent (atomOwner ⟨6079,by decide⟩) 129 (⟨425769,655360,by decide,by decide⟩ : ℚ) (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6079_0_0v (by simp) n6079_0_0t5
private theorem n6079_0_0j6 : SpanFeatureComponent (atomOwner ⟨6079,by decide⟩) 129 (⟨425769,655360,by decide,by decide⟩ : ℚ) (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6079_0_0v (fun _ => activeSpan129) n6079_0_0t6
private theorem n6079_0_0j7 : SpanFeatureComponent (atomOwner ⟨6079,by decide⟩) 129 (⟨425769,655360,by decide,by decide⟩ : ℚ) (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6079_0_0v (by simp) n6079_0_0t7
private theorem n6079_0_0j8 : SpanFeatureComponent (atomOwner ⟨6079,by decide⟩) 129 (⟨425769,655360,by decide,by decide⟩ : ℚ) (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6079_0_0v (by simp) n6079_0_0t8
private theorem n6079_0_0j9 : SpanFeatureComponent (atomOwner ⟨6079,by decide⟩) 129 (⟨425769,655360,by decide,by decide⟩ : ℚ) (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6079_0_0v (by simp) n6079_0_0t9
private theorem n6079_0_0j4 : SpanFeatureComponent (atomOwner ⟨6079,by decide⟩) 129 (⟨425769,655360,by decide,by decide⟩ : ℚ) (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6079_valid endpointValue6080_valid endpointPass6079_4
private theorem n6079_0_0j10 : SpanFeatureComponent (atomOwner ⟨6079,by decide⟩) 129 (⟨425769,655360,by decide,by decide⟩ : ℚ) (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6079_valid endpointValue6080_valid endpointPass6079_10
theorem atomReplay6079 : Numerics.SpanFeatureBounds (atomOwner ⟨6079,by decide⟩) (atomSpan ⟨6079,by decide⟩) (atomLeft ⟨6079,by decide⟩) (atomRight ⟨6079,by decide⟩) := by
  have hs : atomSpan ⟨6079,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6079,by decide⟩ = (⟨425769,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6079,by decide⟩ = (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6079_0_0j0
  · exact n6079_0_0j1
  · exact n6079_0_0j2
  · exact n6079_0_0j3
  · exact n6079_0_0j4
  · exact n6079_0_0j5
  · exact n6079_0_0j6
  · exact n6079_0_0j7
  · exact n6079_0_0j8
  · exact n6079_0_0j9
  · exact n6079_0_0j10

theorem replayPart189 : CoversIndices AtomReplayed 6048 6080 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6048 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6048
  · intro h
    exact atomReplay6049
  · intro h
    exact atomReplay6050
  · intro h
    exact atomReplay6051
  · intro h
    exact atomReplay6052
  · intro h
    exact atomReplay6053
  · intro h
    exact atomReplay6054
  · intro h
    exact atomReplay6055
  · intro h
    exact atomReplay6056
  · intro h
    exact atomReplay6057
  · intro h
    exact atomReplay6058
  · intro h
    exact atomReplay6059
  · intro h
    exact atomReplay6060
  · intro h
    exact atomReplay6061
  · intro h
    exact atomReplay6062
  · intro h
    exact atomReplay6063
  · intro h
    exact atomReplay6064
  · intro h
    exact atomReplay6065
  · intro h
    exact atomReplay6066
  · intro h
    exact atomReplay6067
  · intro h
    exact atomReplay6068
  · intro h
    exact atomReplay6069
  · intro h
    exact atomReplay6070
  · intro h
    exact atomReplay6071
  · intro h
    exact atomReplay6072
  · intro h
    exact atomReplay6073
  · intro h
    exact atomReplay6074
  · intro h
    exact atomReplay6075
  · intro h
    exact atomReplay6076
  · intro h
    exact atomReplay6077
  · intro h
    exact atomReplay6078
  · intro h
    exact atomReplay6079
end Frankl.CertificateFeature
