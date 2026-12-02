import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part168
import Frankl.CertificateFeatureReplay.Part166
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5376_0_0j0 : SpanFeatureComponent (atomOwner ⟨5376,by decide⟩) 128 (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) (⟨135093153,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5376_0_0v (by simp) n5376_0_0t0
private theorem n5376_0_0j1 : SpanFeatureComponent (atomOwner ⟨5376,by decide⟩) 128 (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) (⟨135093153,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5376_0_0v (by simp) n5376_0_0t1
private theorem n5376_0_0j2 : SpanFeatureComponent (atomOwner ⟨5376,by decide⟩) 128 (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) (⟨135093153,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5376_0_0v (by simp) n5376_0_0t2
private theorem n5376_0_0j3 : SpanFeatureComponent (atomOwner ⟨5376,by decide⟩) 128 (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) (⟨135093153,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5376_0_0v (by simp) n5376_0_0t3
private theorem n5376_0_0j5 : SpanFeatureComponent (atomOwner ⟨5376,by decide⟩) 128 (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) (⟨135093153,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5376_0_0v (by simp) n5376_0_0t5
private theorem n5376_0_0j6 : SpanFeatureComponent (atomOwner ⟨5376,by decide⟩) 128 (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) (⟨135093153,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5376_0_0v (fun _ => activeSpan128) n5376_0_0t6
private theorem n5376_0_0j7 : SpanFeatureComponent (atomOwner ⟨5376,by decide⟩) 128 (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) (⟨135093153,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5376_0_0v (by simp) n5376_0_0t7
private theorem n5376_0_0j8 : SpanFeatureComponent (atomOwner ⟨5376,by decide⟩) 128 (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) (⟨135093153,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5376_0_0v (by simp) n5376_0_0t8
private theorem n5376_0_0j9 : SpanFeatureComponent (atomOwner ⟨5376,by decide⟩) 128 (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) (⟨135093153,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5376_0_0v (by simp) n5376_0_0t9
private theorem n5376_0_0j4 : SpanFeatureComponent (atomOwner ⟨5376,by decide⟩) 128 (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) (⟨135093153,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5376_valid endpointValue5377_valid endpointPass5376_4
private theorem n5376_0_0j10 : SpanFeatureComponent (atomOwner ⟨5376,by decide⟩) 128 (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) (⟨135093153,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5376_valid endpointValue5377_valid endpointPass5376_10
theorem atomReplay5376 : Numerics.SpanFeatureBounds (atomOwner ⟨5376,by decide⟩) (atomSpan ⟨5376,by decide⟩) (atomLeft ⟨5376,by decide⟩) (atomRight ⟨5376,by decide⟩) := by
  have hs : atomSpan ⟨5376,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5376,by decide⟩ = (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5376,by decide⟩ = (⟨135093153,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5376_0_0j0
  · exact n5376_0_0j1
  · exact n5376_0_0j2
  · exact n5376_0_0j3
  · exact n5376_0_0j4
  · exact n5376_0_0j5
  · exact n5376_0_0j6
  · exact n5376_0_0j7
  · exact n5376_0_0j8
  · exact n5376_0_0j9
  · exact n5376_0_0j10
private theorem n5377_0_0j0 : SpanFeatureComponent (atomOwner ⟨5377,by decide⟩) 128 (⟨135093153,209715200,by decide,by decide⟩ : ℚ) (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5377_0_0v (by simp) n5377_0_0t0
private theorem n5377_0_0j1 : SpanFeatureComponent (atomOwner ⟨5377,by decide⟩) 128 (⟨135093153,209715200,by decide,by decide⟩ : ℚ) (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5377_0_0v (by simp) n5377_0_0t1
private theorem n5377_0_0j2 : SpanFeatureComponent (atomOwner ⟨5377,by decide⟩) 128 (⟨135093153,209715200,by decide,by decide⟩ : ℚ) (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5377_0_0v (by simp) n5377_0_0t2
private theorem n5377_0_0j3 : SpanFeatureComponent (atomOwner ⟨5377,by decide⟩) 128 (⟨135093153,209715200,by decide,by decide⟩ : ℚ) (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5377_0_0v (by simp) n5377_0_0t3
private theorem n5377_0_0j5 : SpanFeatureComponent (atomOwner ⟨5377,by decide⟩) 128 (⟨135093153,209715200,by decide,by decide⟩ : ℚ) (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5377_0_0v (by simp) n5377_0_0t5
private theorem n5377_0_0j6 : SpanFeatureComponent (atomOwner ⟨5377,by decide⟩) 128 (⟨135093153,209715200,by decide,by decide⟩ : ℚ) (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5377_0_0v (fun _ => activeSpan128) n5377_0_0t6
private theorem n5377_0_0j7 : SpanFeatureComponent (atomOwner ⟨5377,by decide⟩) 128 (⟨135093153,209715200,by decide,by decide⟩ : ℚ) (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5377_0_0v (by simp) n5377_0_0t7
private theorem n5377_0_0j8 : SpanFeatureComponent (atomOwner ⟨5377,by decide⟩) 128 (⟨135093153,209715200,by decide,by decide⟩ : ℚ) (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5377_0_0v (by simp) n5377_0_0t8
private theorem n5377_0_0j9 : SpanFeatureComponent (atomOwner ⟨5377,by decide⟩) 128 (⟨135093153,209715200,by decide,by decide⟩ : ℚ) (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5377_0_0v (by simp) n5377_0_0t9
private theorem n5377_0_0j4 : SpanFeatureComponent (atomOwner ⟨5377,by decide⟩) 128 (⟨135093153,209715200,by decide,by decide⟩ : ℚ) (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5377_valid endpointValue5378_valid endpointPass5377_4
private theorem n5377_0_0j10 : SpanFeatureComponent (atomOwner ⟨5377,by decide⟩) 128 (⟨135093153,209715200,by decide,by decide⟩ : ℚ) (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5377_valid endpointValue5378_valid endpointPass5377_10
theorem atomReplay5377 : Numerics.SpanFeatureBounds (atomOwner ⟨5377,by decide⟩) (atomSpan ⟨5377,by decide⟩) (atomLeft ⟨5377,by decide⟩) (atomRight ⟨5377,by decide⟩) := by
  have hs : atomSpan ⟨5377,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5377,by decide⟩ = (⟨135093153,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5377,by decide⟩ = (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5377_0_0j0
  · exact n5377_0_0j1
  · exact n5377_0_0j2
  · exact n5377_0_0j3
  · exact n5377_0_0j4
  · exact n5377_0_0j5
  · exact n5377_0_0j6
  · exact n5377_0_0j7
  · exact n5377_0_0j8
  · exact n5377_0_0j9
  · exact n5377_0_0j10
private theorem n5378_0_0j0 : SpanFeatureComponent (atomOwner ⟨5378,by decide⟩) 128 (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) (⟨455949937,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5378_0_0v (by simp) n5378_0_0t0
private theorem n5378_0_0j1 : SpanFeatureComponent (atomOwner ⟨5378,by decide⟩) 128 (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) (⟨455949937,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5378_0_0v (by simp) n5378_0_0t1
private theorem n5378_0_0j2 : SpanFeatureComponent (atomOwner ⟨5378,by decide⟩) 128 (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) (⟨455949937,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5378_0_0v (by simp) n5378_0_0t2
private theorem n5378_0_0j3 : SpanFeatureComponent (atomOwner ⟨5378,by decide⟩) 128 (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) (⟨455949937,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5378_0_0v (by simp) n5378_0_0t3
private theorem n5378_0_0j5 : SpanFeatureComponent (atomOwner ⟨5378,by decide⟩) 128 (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) (⟨455949937,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5378_0_0v (by simp) n5378_0_0t5
private theorem n5378_0_0j6 : SpanFeatureComponent (atomOwner ⟨5378,by decide⟩) 128 (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) (⟨455949937,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5378_0_0v (fun _ => activeSpan128) n5378_0_0t6
private theorem n5378_0_0j7 : SpanFeatureComponent (atomOwner ⟨5378,by decide⟩) 128 (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) (⟨455949937,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5378_0_0v (by simp) n5378_0_0t7
private theorem n5378_0_0j8 : SpanFeatureComponent (atomOwner ⟨5378,by decide⟩) 128 (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) (⟨455949937,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5378_0_0v (by simp) n5378_0_0t8
private theorem n5378_0_0j9 : SpanFeatureComponent (atomOwner ⟨5378,by decide⟩) 128 (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) (⟨455949937,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5378_0_0v (by simp) n5378_0_0t9
private theorem n5378_0_0j4 : SpanFeatureComponent (atomOwner ⟨5378,by decide⟩) 128 (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) (⟨455949937,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5378_valid endpointValue5379_valid endpointPass5378_4
private theorem n5378_0_0j10 : SpanFeatureComponent (atomOwner ⟨5378,by decide⟩) 128 (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) (⟨455949937,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5378_valid endpointValue5379_valid endpointPass5378_10
theorem atomReplay5378 : Numerics.SpanFeatureBounds (atomOwner ⟨5378,by decide⟩) (atomSpan ⟨5378,by decide⟩) (atomLeft ⟨5378,by decide⟩) (atomRight ⟨5378,by decide⟩) := by
  have hs : atomSpan ⟨5378,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5378,by decide⟩ = (⟨29180459069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5378,by decide⟩ = (⟨455949937,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5378_0_0j0
  · exact n5378_0_0j1
  · exact n5378_0_0j2
  · exact n5378_0_0j3
  · exact n5378_0_0j4
  · exact n5378_0_0j5
  · exact n5378_0_0j6
  · exact n5378_0_0j7
  · exact n5378_0_0j8
  · exact n5378_0_0j9
  · exact n5378_0_0j10
private theorem n5379_0_0j0 : SpanFeatureComponent (atomOwner ⟨5379,by decide⟩) 128 (⟨455949937,707788800,by decide,by decide⟩ : ℚ) (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5379_0_0v (by simp) n5379_0_0t0
private theorem n5379_0_0j1 : SpanFeatureComponent (atomOwner ⟨5379,by decide⟩) 128 (⟨455949937,707788800,by decide,by decide⟩ : ℚ) (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5379_0_0v (by simp) n5379_0_0t1
private theorem n5379_0_0j2 : SpanFeatureComponent (atomOwner ⟨5379,by decide⟩) 128 (⟨455949937,707788800,by decide,by decide⟩ : ℚ) (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5379_0_0v (by simp) n5379_0_0t2
private theorem n5379_0_0j3 : SpanFeatureComponent (atomOwner ⟨5379,by decide⟩) 128 (⟨455949937,707788800,by decide,by decide⟩ : ℚ) (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5379_0_0v (by simp) n5379_0_0t3
private theorem n5379_0_0j5 : SpanFeatureComponent (atomOwner ⟨5379,by decide⟩) 128 (⟨455949937,707788800,by decide,by decide⟩ : ℚ) (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5379_0_0v (by simp) n5379_0_0t5
private theorem n5379_0_0j6 : SpanFeatureComponent (atomOwner ⟨5379,by decide⟩) 128 (⟨455949937,707788800,by decide,by decide⟩ : ℚ) (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5379_0_0v (fun _ => activeSpan128) n5379_0_0t6
private theorem n5379_0_0j7 : SpanFeatureComponent (atomOwner ⟨5379,by decide⟩) 128 (⟨455949937,707788800,by decide,by decide⟩ : ℚ) (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5379_0_0v (by simp) n5379_0_0t7
private theorem n5379_0_0j8 : SpanFeatureComponent (atomOwner ⟨5379,by decide⟩) 128 (⟨455949937,707788800,by decide,by decide⟩ : ℚ) (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5379_0_0v (by simp) n5379_0_0t8
private theorem n5379_0_0j9 : SpanFeatureComponent (atomOwner ⟨5379,by decide⟩) 128 (⟨455949937,707788800,by decide,by decide⟩ : ℚ) (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5379_0_0v (by simp) n5379_0_0t9
private theorem n5379_0_0j4 : SpanFeatureComponent (atomOwner ⟨5379,by decide⟩) 128 (⟨455949937,707788800,by decide,by decide⟩ : ℚ) (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5379_valid endpointValue5380_valid endpointPass5379_4
private theorem n5379_0_0j10 : SpanFeatureComponent (atomOwner ⟨5379,by decide⟩) 128 (⟨455949937,707788800,by decide,by decide⟩ : ℚ) (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5379_valid endpointValue5380_valid endpointPass5379_10
theorem atomReplay5379 : Numerics.SpanFeatureBounds (atomOwner ⟨5379,by decide⟩) (atomSpan ⟨5379,by decide⟩) (atomLeft ⟨5379,by decide⟩) (atomRight ⟨5379,by decide⟩) := by
  have hs : atomSpan ⟨5379,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5379,by decide⟩ = (⟨455949937,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5379,by decide⟩ = (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5379_0_0j0
  · exact n5379_0_0j1
  · exact n5379_0_0j2
  · exact n5379_0_0j3
  · exact n5379_0_0j4
  · exact n5379_0_0j5
  · exact n5379_0_0j6
  · exact n5379_0_0j7
  · exact n5379_0_0j8
  · exact n5379_0_0j9
  · exact n5379_0_0j10
private theorem n5380_0_0j0 : SpanFeatureComponent (atomOwner ⟨5380,by decide⟩) 128 (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5380_0_0v (by simp) n5380_0_0t0
private theorem n5380_0_0j1 : SpanFeatureComponent (atomOwner ⟨5380,by decide⟩) 128 (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5380_0_0v (by simp) n5380_0_0t1
private theorem n5380_0_0j2 : SpanFeatureComponent (atomOwner ⟨5380,by decide⟩) 128 (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5380_0_0v (by simp) n5380_0_0t2
private theorem n5380_0_0j3 : SpanFeatureComponent (atomOwner ⟨5380,by decide⟩) 128 (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5380_0_0v (by simp) n5380_0_0t3
private theorem n5380_0_0j5 : SpanFeatureComponent (atomOwner ⟨5380,by decide⟩) 128 (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5380_0_0v (by simp) n5380_0_0t5
private theorem n5380_0_0j6 : SpanFeatureComponent (atomOwner ⟨5380,by decide⟩) 128 (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5380_0_0v (fun _ => activeSpan128) n5380_0_0t6
private theorem n5380_0_0j7 : SpanFeatureComponent (atomOwner ⟨5380,by decide⟩) 128 (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5380_0_0v (by simp) n5380_0_0t7
private theorem n5380_0_0j8 : SpanFeatureComponent (atomOwner ⟨5380,by decide⟩) 128 (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5380_0_0v (by simp) n5380_0_0t8
private theorem n5380_0_0j9 : SpanFeatureComponent (atomOwner ⟨5380,by decide⟩) 128 (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5380_0_0v (by simp) n5380_0_0t9
private theorem n5380_0_0j4 : SpanFeatureComponent (atomOwner ⟨5380,by decide⟩) 128 (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5380_valid endpointValue5381_valid endpointPass5380_4
private theorem n5380_0_0j10 : SpanFeatureComponent (atomOwner ⟨5380,by decide⟩) 128 (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5380_valid endpointValue5381_valid endpointPass5380_10
theorem atomReplay5380 : Numerics.SpanFeatureBounds (atomOwner ⟨5380,by decide⟩) (atomSpan ⟨5380,by decide⟩) (atomLeft ⟨5380,by decide⟩) (atomRight ⟨5380,by decide⟩) := by
  have hs : atomSpan ⟨5380,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5380,by decide⟩ = (⟨1080782657,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5380,by decide⟩ = (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5380_0_0j0
  · exact n5380_0_0j1
  · exact n5380_0_0j2
  · exact n5380_0_0j3
  · exact n5380_0_0j4
  · exact n5380_0_0j5
  · exact n5380_0_0j6
  · exact n5380_0_0j7
  · exact n5380_0_0j8
  · exact n5380_0_0j9
  · exact n5380_0_0j10
private theorem n5381_0_0j0 : SpanFeatureComponent (atomOwner ⟨5381,by decide⟩) 128 (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5381_0_0v (by simp) n5381_0_0t0
private theorem n5381_0_0j1 : SpanFeatureComponent (atomOwner ⟨5381,by decide⟩) 128 (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5381_0_0v (by simp) n5381_0_0t1
private theorem n5381_0_0j2 : SpanFeatureComponent (atomOwner ⟨5381,by decide⟩) 128 (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5381_0_0v (by simp) n5381_0_0t2
private theorem n5381_0_0j3 : SpanFeatureComponent (atomOwner ⟨5381,by decide⟩) 128 (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5381_0_0v (by simp) n5381_0_0t3
private theorem n5381_0_0j5 : SpanFeatureComponent (atomOwner ⟨5381,by decide⟩) 128 (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5381_0_0v (by simp) n5381_0_0t5
private theorem n5381_0_0j6 : SpanFeatureComponent (atomOwner ⟨5381,by decide⟩) 128 (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5381_0_0v (fun _ => activeSpan128) n5381_0_0t6
private theorem n5381_0_0j7 : SpanFeatureComponent (atomOwner ⟨5381,by decide⟩) 128 (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5381_0_0v (by simp) n5381_0_0t7
private theorem n5381_0_0j8 : SpanFeatureComponent (atomOwner ⟨5381,by decide⟩) 128 (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5381_0_0v (by simp) n5381_0_0t8
private theorem n5381_0_0j9 : SpanFeatureComponent (atomOwner ⟨5381,by decide⟩) 128 (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5381_0_0v (by simp) n5381_0_0t9
private theorem n5381_0_0j4 : SpanFeatureComponent (atomOwner ⟨5381,by decide⟩) 128 (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5381_valid endpointValue5382_valid endpointPass5381_4
private theorem n5381_0_0j10 : SpanFeatureComponent (atomOwner ⟨5381,by decide⟩) 128 (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5381_valid endpointValue5382_valid endpointPass5381_10
theorem atomReplay5381 : Numerics.SpanFeatureBounds (atomOwner ⟨5381,by decide⟩) (atomSpan ⟨5381,by decide⟩) (atomLeft ⟨5381,by decide⟩) (atomRight ⟨5381,by decide⟩) := by
  have hs : atomSpan ⟨5381,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5381,by decide⟩ = (⟨3647683297,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5381,by decide⟩ = (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5381_0_0j0
  · exact n5381_0_0j1
  · exact n5381_0_0j2
  · exact n5381_0_0j3
  · exact n5381_0_0j4
  · exact n5381_0_0j5
  · exact n5381_0_0j6
  · exact n5381_0_0j7
  · exact n5381_0_0j8
  · exact n5381_0_0j9
  · exact n5381_0_0j10
private theorem n5382_0_0j0 : SpanFeatureComponent (atomOwner ⟨5382,by decide⟩) 128 (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) (⟨4123,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5382_0_0v (by simp) n5382_0_0t0
private theorem n5382_0_0j1 : SpanFeatureComponent (atomOwner ⟨5382,by decide⟩) 128 (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) (⟨4123,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5382_0_0v (by simp) n5382_0_0t1
private theorem n5382_0_0j2 : SpanFeatureComponent (atomOwner ⟨5382,by decide⟩) 128 (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) (⟨4123,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5382_0_0v (by simp) n5382_0_0t2
private theorem n5382_0_0j3 : SpanFeatureComponent (atomOwner ⟨5382,by decide⟩) 128 (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) (⟨4123,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5382_0_0v (by simp) n5382_0_0t3
private theorem n5382_0_0j5 : SpanFeatureComponent (atomOwner ⟨5382,by decide⟩) 128 (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) (⟨4123,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5382_0_0v (by simp) n5382_0_0t5
private theorem n5382_0_0j6 : SpanFeatureComponent (atomOwner ⟨5382,by decide⟩) 128 (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) (⟨4123,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5382_0_0v (fun _ => activeSpan128) n5382_0_0t6
private theorem n5382_0_0j7 : SpanFeatureComponent (atomOwner ⟨5382,by decide⟩) 128 (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) (⟨4123,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5382_0_0v (by simp) n5382_0_0t7
private theorem n5382_0_0j8 : SpanFeatureComponent (atomOwner ⟨5382,by decide⟩) 128 (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) (⟨4123,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5382_0_0v (by simp) n5382_0_0t8
private theorem n5382_0_0j9 : SpanFeatureComponent (atomOwner ⟨5382,by decide⟩) 128 (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) (⟨4123,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5382_0_0v (by simp) n5382_0_0t9
private theorem n5382_0_0j4 : SpanFeatureComponent (atomOwner ⟨5382,by decide⟩) 128 (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) (⟨4123,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5382_valid endpointValue5383_valid endpointPass5382_4
private theorem n5382_0_0j10 : SpanFeatureComponent (atomOwner ⟨5382,by decide⟩) 128 (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) (⟨4123,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5382_valid endpointValue5383_valid endpointPass5382_10
theorem atomReplay5382 : Numerics.SpanFeatureBounds (atomOwner ⟨5382,by decide⟩) (atomSpan ⟨5382,by decide⟩) (atomLeft ⟨5382,by decide⟩) (atomRight ⟨5382,by decide⟩) := by
  have hs : atomSpan ⟨5382,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5382,by decide⟩ = (⟨29181799873,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5382,by decide⟩ = (⟨4123,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5382_0_0j0
  · exact n5382_0_0j1
  · exact n5382_0_0j2
  · exact n5382_0_0j3
  · exact n5382_0_0j4
  · exact n5382_0_0j5
  · exact n5382_0_0j6
  · exact n5382_0_0j7
  · exact n5382_0_0j8
  · exact n5382_0_0j9
  · exact n5382_0_0j10
private theorem n5383_0_0j0 : SpanFeatureComponent (atomOwner ⟨5383,by decide⟩) 128 (⟨4123,6400,by decide,by decide⟩ : ℚ) (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5383_0_0v (by simp) n5383_0_0t0
private theorem n5383_0_0j1 : SpanFeatureComponent (atomOwner ⟨5383,by decide⟩) 128 (⟨4123,6400,by decide,by decide⟩ : ℚ) (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5383_0_0v (by simp) n5383_0_0t1
private theorem n5383_0_0j2 : SpanFeatureComponent (atomOwner ⟨5383,by decide⟩) 128 (⟨4123,6400,by decide,by decide⟩ : ℚ) (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5383_0_0v (by simp) n5383_0_0t2
private theorem n5383_0_0j3 : SpanFeatureComponent (atomOwner ⟨5383,by decide⟩) 128 (⟨4123,6400,by decide,by decide⟩ : ℚ) (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5383_0_0v (by simp) n5383_0_0t3
private theorem n5383_0_0j5 : SpanFeatureComponent (atomOwner ⟨5383,by decide⟩) 128 (⟨4123,6400,by decide,by decide⟩ : ℚ) (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5383_0_0v (by simp) n5383_0_0t5
private theorem n5383_0_0j6 : SpanFeatureComponent (atomOwner ⟨5383,by decide⟩) 128 (⟨4123,6400,by decide,by decide⟩ : ℚ) (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5383_0_0v (fun _ => activeSpan128) n5383_0_0t6
private theorem n5383_0_0j7 : SpanFeatureComponent (atomOwner ⟨5383,by decide⟩) 128 (⟨4123,6400,by decide,by decide⟩ : ℚ) (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5383_0_0v (by simp) n5383_0_0t7
private theorem n5383_0_0j8 : SpanFeatureComponent (atomOwner ⟨5383,by decide⟩) 128 (⟨4123,6400,by decide,by decide⟩ : ℚ) (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5383_0_0v (by simp) n5383_0_0t8
private theorem n5383_0_0j9 : SpanFeatureComponent (atomOwner ⟨5383,by decide⟩) 128 (⟨4123,6400,by decide,by decide⟩ : ℚ) (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5383_0_0v (by simp) n5383_0_0t9
private theorem n5383_0_0j4 : SpanFeatureComponent (atomOwner ⟨5383,by decide⟩) 128 (⟨4123,6400,by decide,by decide⟩ : ℚ) (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5383_valid endpointValue5384_valid endpointPass5383_4
private theorem n5383_0_0j10 : SpanFeatureComponent (atomOwner ⟨5383,by decide⟩) 128 (⟨4123,6400,by decide,by decide⟩ : ℚ) (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5383_valid endpointValue5384_valid endpointPass5383_10
theorem atomReplay5383 : Numerics.SpanFeatureBounds (atomOwner ⟨5383,by decide⟩) (atomSpan ⟨5383,by decide⟩) (atomLeft ⟨5383,by decide⟩) (atomRight ⟨5383,by decide⟩) := by
  have hs : atomSpan ⟨5383,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5383,by decide⟩ = (⟨4123,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5383,by decide⟩ = (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5383_0_0j0
  · exact n5383_0_0j1
  · exact n5383_0_0j2
  · exact n5383_0_0j3
  · exact n5383_0_0j4
  · exact n5383_0_0j5
  · exact n5383_0_0j6
  · exact n5383_0_0j7
  · exact n5383_0_0j8
  · exact n5383_0_0j9
  · exact n5383_0_0j10
private theorem n5384_0_0j0 : SpanFeatureComponent (atomOwner ⟨5384,by decide⟩) 128 (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5384_0_0v (by simp) n5384_0_0t0
private theorem n5384_0_0j1 : SpanFeatureComponent (atomOwner ⟨5384,by decide⟩) 128 (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5384_0_0v (by simp) n5384_0_0t1
private theorem n5384_0_0j2 : SpanFeatureComponent (atomOwner ⟨5384,by decide⟩) 128 (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5384_0_0v (by simp) n5384_0_0t2
private theorem n5384_0_0j3 : SpanFeatureComponent (atomOwner ⟨5384,by decide⟩) 128 (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5384_0_0v (by simp) n5384_0_0t3
private theorem n5384_0_0j5 : SpanFeatureComponent (atomOwner ⟨5384,by decide⟩) 128 (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5384_0_0v (by simp) n5384_0_0t5
private theorem n5384_0_0j6 : SpanFeatureComponent (atomOwner ⟨5384,by decide⟩) 128 (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5384_0_0v (fun _ => activeSpan128) n5384_0_0t6
private theorem n5384_0_0j7 : SpanFeatureComponent (atomOwner ⟨5384,by decide⟩) 128 (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5384_0_0v (by simp) n5384_0_0t7
private theorem n5384_0_0j8 : SpanFeatureComponent (atomOwner ⟨5384,by decide⟩) 128 (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5384_0_0v (by simp) n5384_0_0t8
private theorem n5384_0_0j9 : SpanFeatureComponent (atomOwner ⟨5384,by decide⟩) 128 (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5384_0_0v (by simp) n5384_0_0t9
private theorem n5384_0_0j4 : SpanFeatureComponent (atomOwner ⟨5384,by decide⟩) 128 (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5384_valid endpointValue5385_valid endpointPass5384_4
private theorem n5384_0_0j10 : SpanFeatureComponent (atomOwner ⟨5384,by decide⟩) 128 (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5384_valid endpointValue5385_valid endpointPass5384_10
theorem atomReplay5384 : Numerics.SpanFeatureBounds (atomOwner ⟨5384,by decide⟩) (atomSpan ⟨5384,by decide⟩) (atomLeft ⟨5384,by decide⟩) (atomRight ⟨5384,by decide⟩) := by
  have hs : atomSpan ⟨5384,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5384,by decide⟩ = (⟨29182463423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5384,by decide⟩ = (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5384_0_0j0
  · exact n5384_0_0j1
  · exact n5384_0_0j2
  · exact n5384_0_0j3
  · exact n5384_0_0j4
  · exact n5384_0_0j5
  · exact n5384_0_0j6
  · exact n5384_0_0j7
  · exact n5384_0_0j8
  · exact n5384_0_0j9
  · exact n5384_0_0j10
private theorem n5385_0_0j0 : SpanFeatureComponent (atomOwner ⟨5385,by decide⟩) 128 (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5385_0_0v (by simp) n5385_0_0t0
private theorem n5385_0_0j1 : SpanFeatureComponent (atomOwner ⟨5385,by decide⟩) 128 (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5385_0_0v (by simp) n5385_0_0t1
private theorem n5385_0_0j2 : SpanFeatureComponent (atomOwner ⟨5385,by decide⟩) 128 (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5385_0_0v (by simp) n5385_0_0t2
private theorem n5385_0_0j3 : SpanFeatureComponent (atomOwner ⟨5385,by decide⟩) 128 (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5385_0_0v (by simp) n5385_0_0t3
private theorem n5385_0_0j5 : SpanFeatureComponent (atomOwner ⟨5385,by decide⟩) 128 (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5385_0_0v (by simp) n5385_0_0t5
private theorem n5385_0_0j6 : SpanFeatureComponent (atomOwner ⟨5385,by decide⟩) 128 (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5385_0_0v (fun _ => activeSpan128) n5385_0_0t6
private theorem n5385_0_0j7 : SpanFeatureComponent (atomOwner ⟨5385,by decide⟩) 128 (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5385_0_0v (by simp) n5385_0_0t7
private theorem n5385_0_0j8 : SpanFeatureComponent (atomOwner ⟨5385,by decide⟩) 128 (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5385_0_0v (by simp) n5385_0_0t8
private theorem n5385_0_0j9 : SpanFeatureComponent (atomOwner ⟨5385,by decide⟩) 128 (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5385_0_0v (by simp) n5385_0_0t9
private theorem n5385_0_0j4 : SpanFeatureComponent (atomOwner ⟨5385,by decide⟩) 128 (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5385_valid endpointValue5386_valid endpointPass5385_4
private theorem n5385_0_0j10 : SpanFeatureComponent (atomOwner ⟨5385,by decide⟩) 128 (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5385_valid endpointValue5386_valid endpointPass5385_10
theorem atomReplay5385 : Numerics.SpanFeatureBounds (atomOwner ⟨5385,by decide⟩) (atomSpan ⟨5385,by decide⟩) (atomLeft ⟨5385,by decide⟩) (atomRight ⟨5385,by decide⟩) := by
  have hs : atomSpan ⟨5385,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5385,by decide⟩ = (⟨3647849183,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5385,by decide⟩ = (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5385_0_0j0
  · exact n5385_0_0j1
  · exact n5385_0_0j2
  · exact n5385_0_0j3
  · exact n5385_0_0j4
  · exact n5385_0_0j5
  · exact n5385_0_0j6
  · exact n5385_0_0j7
  · exact n5385_0_0j8
  · exact n5385_0_0j9
  · exact n5385_0_0j10
private theorem n5386_0_0j0 : SpanFeatureComponent (atomOwner ⟨5386,by decide⟩) 128 (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) (⟨455991407,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5386_0_0v (by simp) n5386_0_0t0
private theorem n5386_0_0j1 : SpanFeatureComponent (atomOwner ⟨5386,by decide⟩) 128 (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) (⟨455991407,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5386_0_0v (by simp) n5386_0_0t1
private theorem n5386_0_0j2 : SpanFeatureComponent (atomOwner ⟨5386,by decide⟩) 128 (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) (⟨455991407,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5386_0_0v (by simp) n5386_0_0t2
private theorem n5386_0_0j3 : SpanFeatureComponent (atomOwner ⟨5386,by decide⟩) 128 (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) (⟨455991407,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5386_0_0v (by simp) n5386_0_0t3
private theorem n5386_0_0j5 : SpanFeatureComponent (atomOwner ⟨5386,by decide⟩) 128 (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) (⟨455991407,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5386_0_0v (by simp) n5386_0_0t5
private theorem n5386_0_0j6 : SpanFeatureComponent (atomOwner ⟨5386,by decide⟩) 128 (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) (⟨455991407,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5386_0_0v (fun _ => activeSpan128) n5386_0_0t6
private theorem n5386_0_0j7 : SpanFeatureComponent (atomOwner ⟨5386,by decide⟩) 128 (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) (⟨455991407,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5386_0_0v (by simp) n5386_0_0t7
private theorem n5386_0_0j8 : SpanFeatureComponent (atomOwner ⟨5386,by decide⟩) 128 (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) (⟨455991407,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5386_0_0v (by simp) n5386_0_0t8
private theorem n5386_0_0j9 : SpanFeatureComponent (atomOwner ⟨5386,by decide⟩) 128 (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) (⟨455991407,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5386_0_0v (by simp) n5386_0_0t9
private theorem n5386_0_0j4 : SpanFeatureComponent (atomOwner ⟨5386,by decide⟩) 128 (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) (⟨455991407,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5386_valid endpointValue5387_valid endpointPass5386_4
private theorem n5386_0_0j10 : SpanFeatureComponent (atomOwner ⟨5386,by decide⟩) 128 (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) (⟨455991407,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5386_valid endpointValue5387_valid endpointPass5386_10
theorem atomReplay5386 : Numerics.SpanFeatureBounds (atomOwner ⟨5386,by decide⟩) (atomSpan ⟨5386,by decide⟩) (atomLeft ⟨5386,by decide⟩) (atomRight ⟨5386,by decide⟩) := by
  have hs : atomSpan ⟨5386,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5386,by decide⟩ = (⟨1080856383,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5386,by decide⟩ = (⟨455991407,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5386_0_0j0
  · exact n5386_0_0j1
  · exact n5386_0_0j2
  · exact n5386_0_0j3
  · exact n5386_0_0j4
  · exact n5386_0_0j5
  · exact n5386_0_0j6
  · exact n5386_0_0j7
  · exact n5386_0_0j8
  · exact n5386_0_0j9
  · exact n5386_0_0j10
private theorem n5387_0_0j0 : SpanFeatureComponent (atomOwner ⟨5387,by decide⟩) 128 (⟨455991407,707788800,by decide,by decide⟩ : ℚ) (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5387_0_0v (by simp) n5387_0_0t0
private theorem n5387_0_0j1 : SpanFeatureComponent (atomOwner ⟨5387,by decide⟩) 128 (⟨455991407,707788800,by decide,by decide⟩ : ℚ) (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5387_0_0v (by simp) n5387_0_0t1
private theorem n5387_0_0j2 : SpanFeatureComponent (atomOwner ⟨5387,by decide⟩) 128 (⟨455991407,707788800,by decide,by decide⟩ : ℚ) (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5387_0_0v (by simp) n5387_0_0t2
private theorem n5387_0_0j3 : SpanFeatureComponent (atomOwner ⟨5387,by decide⟩) 128 (⟨455991407,707788800,by decide,by decide⟩ : ℚ) (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5387_0_0v (by simp) n5387_0_0t3
private theorem n5387_0_0j5 : SpanFeatureComponent (atomOwner ⟨5387,by decide⟩) 128 (⟨455991407,707788800,by decide,by decide⟩ : ℚ) (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5387_0_0v (by simp) n5387_0_0t5
private theorem n5387_0_0j6 : SpanFeatureComponent (atomOwner ⟨5387,by decide⟩) 128 (⟨455991407,707788800,by decide,by decide⟩ : ℚ) (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5387_0_0v (fun _ => activeSpan128) n5387_0_0t6
private theorem n5387_0_0j7 : SpanFeatureComponent (atomOwner ⟨5387,by decide⟩) 128 (⟨455991407,707788800,by decide,by decide⟩ : ℚ) (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5387_0_0v (by simp) n5387_0_0t7
private theorem n5387_0_0j8 : SpanFeatureComponent (atomOwner ⟨5387,by decide⟩) 128 (⟨455991407,707788800,by decide,by decide⟩ : ℚ) (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5387_0_0v (by simp) n5387_0_0t8
private theorem n5387_0_0j9 : SpanFeatureComponent (atomOwner ⟨5387,by decide⟩) 128 (⟨455991407,707788800,by decide,by decide⟩ : ℚ) (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5387_0_0v (by simp) n5387_0_0t9
private theorem n5387_0_0j4 : SpanFeatureComponent (atomOwner ⟨5387,by decide⟩) 128 (⟨455991407,707788800,by decide,by decide⟩ : ℚ) (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5387_valid endpointValue5388_valid endpointPass5387_4
private theorem n5387_0_0j10 : SpanFeatureComponent (atomOwner ⟨5387,by decide⟩) 128 (⟨455991407,707788800,by decide,by decide⟩ : ℚ) (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5387_valid endpointValue5388_valid endpointPass5387_10
theorem atomReplay5387 : Numerics.SpanFeatureBounds (atomOwner ⟨5387,by decide⟩) (atomSpan ⟨5387,by decide⟩) (atomLeft ⟨5387,by decide⟩) (atomRight ⟨5387,by decide⟩) := by
  have hs : atomSpan ⟨5387,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5387,by decide⟩ = (⟨455991407,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5387,by decide⟩ = (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5387_0_0j0
  · exact n5387_0_0j1
  · exact n5387_0_0j2
  · exact n5387_0_0j3
  · exact n5387_0_0j4
  · exact n5387_0_0j5
  · exact n5387_0_0j6
  · exact n5387_0_0j7
  · exact n5387_0_0j8
  · exact n5387_0_0j9
  · exact n5387_0_0j10
private theorem n5388_0_0j0 : SpanFeatureComponent (atomOwner ⟨5388,by decide⟩) 128 (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) (⟨135111583,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5388_0_0v (by simp) n5388_0_0t0
private theorem n5388_0_0j1 : SpanFeatureComponent (atomOwner ⟨5388,by decide⟩) 128 (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) (⟨135111583,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5388_0_0v (by simp) n5388_0_0t1
private theorem n5388_0_0j2 : SpanFeatureComponent (atomOwner ⟨5388,by decide⟩) 128 (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) (⟨135111583,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5388_0_0v (by simp) n5388_0_0t2
private theorem n5388_0_0j3 : SpanFeatureComponent (atomOwner ⟨5388,by decide⟩) 128 (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) (⟨135111583,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5388_0_0v (by simp) n5388_0_0t3
private theorem n5388_0_0j5 : SpanFeatureComponent (atomOwner ⟨5388,by decide⟩) 128 (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) (⟨135111583,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5388_0_0v (by simp) n5388_0_0t5
private theorem n5388_0_0j6 : SpanFeatureComponent (atomOwner ⟨5388,by decide⟩) 128 (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) (⟨135111583,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5388_0_0v (fun _ => activeSpan128) n5388_0_0t6
private theorem n5388_0_0j7 : SpanFeatureComponent (atomOwner ⟨5388,by decide⟩) 128 (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) (⟨135111583,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5388_0_0v (by simp) n5388_0_0t7
private theorem n5388_0_0j8 : SpanFeatureComponent (atomOwner ⟨5388,by decide⟩) 128 (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) (⟨135111583,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5388_0_0v (by simp) n5388_0_0t8
private theorem n5388_0_0j9 : SpanFeatureComponent (atomOwner ⟨5388,by decide⟩) 128 (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) (⟨135111583,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5388_0_0v (by simp) n5388_0_0t9
private theorem n5388_0_0j4 : SpanFeatureComponent (atomOwner ⟨5388,by decide⟩) 128 (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) (⟨135111583,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5388_valid endpointValue5389_valid endpointPass5388_4
private theorem n5388_0_0j10 : SpanFeatureComponent (atomOwner ⟨5388,by decide⟩) 128 (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) (⟨135111583,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5388_valid endpointValue5389_valid endpointPass5388_10
theorem atomReplay5388 : Numerics.SpanFeatureBounds (atomOwner ⟨5388,by decide⟩) (atomSpan ⟨5388,by decide⟩) (atomLeft ⟨5388,by decide⟩) (atomRight ⟨5388,by decide⟩) := by
  have hs : atomSpan ⟨5388,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5388,by decide⟩ = (⟨29183776579,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5388,by decide⟩ = (⟨135111583,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5388_0_0j0
  · exact n5388_0_0j1
  · exact n5388_0_0j2
  · exact n5388_0_0j3
  · exact n5388_0_0j4
  · exact n5388_0_0j5
  · exact n5388_0_0j6
  · exact n5388_0_0j7
  · exact n5388_0_0j8
  · exact n5388_0_0j9
  · exact n5388_0_0j10
private theorem n5389_0_0j0 : SpanFeatureComponent (atomOwner ⟨5389,by decide⟩) 128 (⟨135111583,209715200,by decide,by decide⟩ : ℚ) (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5389_0_0v (by simp) n5389_0_0t0
private theorem n5389_0_0j1 : SpanFeatureComponent (atomOwner ⟨5389,by decide⟩) 128 (⟨135111583,209715200,by decide,by decide⟩ : ℚ) (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5389_0_0v (by simp) n5389_0_0t1
private theorem n5389_0_0j2 : SpanFeatureComponent (atomOwner ⟨5389,by decide⟩) 128 (⟨135111583,209715200,by decide,by decide⟩ : ℚ) (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5389_0_0v (by simp) n5389_0_0t2
private theorem n5389_0_0j3 : SpanFeatureComponent (atomOwner ⟨5389,by decide⟩) 128 (⟨135111583,209715200,by decide,by decide⟩ : ℚ) (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5389_0_0v (by simp) n5389_0_0t3
private theorem n5389_0_0j5 : SpanFeatureComponent (atomOwner ⟨5389,by decide⟩) 128 (⟨135111583,209715200,by decide,by decide⟩ : ℚ) (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5389_0_0v (by simp) n5389_0_0t5
private theorem n5389_0_0j6 : SpanFeatureComponent (atomOwner ⟨5389,by decide⟩) 128 (⟨135111583,209715200,by decide,by decide⟩ : ℚ) (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5389_0_0v (fun _ => activeSpan128) n5389_0_0t6
private theorem n5389_0_0j7 : SpanFeatureComponent (atomOwner ⟨5389,by decide⟩) 128 (⟨135111583,209715200,by decide,by decide⟩ : ℚ) (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5389_0_0v (by simp) n5389_0_0t7
private theorem n5389_0_0j8 : SpanFeatureComponent (atomOwner ⟨5389,by decide⟩) 128 (⟨135111583,209715200,by decide,by decide⟩ : ℚ) (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5389_0_0v (by simp) n5389_0_0t8
private theorem n5389_0_0j9 : SpanFeatureComponent (atomOwner ⟨5389,by decide⟩) 128 (⟨135111583,209715200,by decide,by decide⟩ : ℚ) (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5389_0_0v (by simp) n5389_0_0t9
private theorem n5389_0_0j4 : SpanFeatureComponent (atomOwner ⟨5389,by decide⟩) 128 (⟨135111583,209715200,by decide,by decide⟩ : ℚ) (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5389_valid endpointValue5390_valid endpointPass5389_4
private theorem n5389_0_0j10 : SpanFeatureComponent (atomOwner ⟨5389,by decide⟩) 128 (⟨135111583,209715200,by decide,by decide⟩ : ℚ) (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5389_valid endpointValue5390_valid endpointPass5389_10
theorem atomReplay5389 : Numerics.SpanFeatureBounds (atomOwner ⟨5389,by decide⟩) (atomSpan ⟨5389,by decide⟩) (atomLeft ⟨5389,by decide⟩) (atomRight ⟨5389,by decide⟩) := by
  have hs : atomSpan ⟨5389,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5389,by decide⟩ = (⟨135111583,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5389,by decide⟩ = (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5389_0_0j0
  · exact n5389_0_0j1
  · exact n5389_0_0j2
  · exact n5389_0_0j3
  · exact n5389_0_0j4
  · exact n5389_0_0j5
  · exact n5389_0_0j6
  · exact n5389_0_0j7
  · exact n5389_0_0j8
  · exact n5389_0_0j9
  · exact n5389_0_0j10
private theorem n5390_0_0j0 : SpanFeatureComponent (atomOwner ⟨5390,by decide⟩) 128 (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) (⟨57001463,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5390_0_0v (by simp) n5390_0_0t0
private theorem n5390_0_0j1 : SpanFeatureComponent (atomOwner ⟨5390,by decide⟩) 128 (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) (⟨57001463,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5390_0_0v (by simp) n5390_0_0t1
private theorem n5390_0_0j2 : SpanFeatureComponent (atomOwner ⟨5390,by decide⟩) 128 (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) (⟨57001463,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5390_0_0v (by simp) n5390_0_0t2
private theorem n5390_0_0j3 : SpanFeatureComponent (atomOwner ⟨5390,by decide⟩) 128 (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) (⟨57001463,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5390_0_0v (by simp) n5390_0_0t3
private theorem n5390_0_0j5 : SpanFeatureComponent (atomOwner ⟨5390,by decide⟩) 128 (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) (⟨57001463,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5390_0_0v (by simp) n5390_0_0t5
private theorem n5390_0_0j6 : SpanFeatureComponent (atomOwner ⟨5390,by decide⟩) 128 (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) (⟨57001463,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5390_0_0v (fun _ => activeSpan128) n5390_0_0t6
private theorem n5390_0_0j7 : SpanFeatureComponent (atomOwner ⟨5390,by decide⟩) 128 (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) (⟨57001463,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5390_0_0v (by simp) n5390_0_0t7
private theorem n5390_0_0j8 : SpanFeatureComponent (atomOwner ⟨5390,by decide⟩) 128 (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) (⟨57001463,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5390_0_0v (by simp) n5390_0_0t8
private theorem n5390_0_0j9 : SpanFeatureComponent (atomOwner ⟨5390,by decide⟩) 128 (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) (⟨57001463,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5390_0_0v (by simp) n5390_0_0t9
private theorem n5390_0_0j4 : SpanFeatureComponent (atomOwner ⟨5390,by decide⟩) 128 (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) (⟨57001463,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5390_valid endpointValue5391_valid endpointPass5390_4
private theorem n5390_0_0j10 : SpanFeatureComponent (atomOwner ⟨5390,by decide⟩) 128 (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) (⟨57001463,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5390_valid endpointValue5391_valid endpointPass5390_10
theorem atomReplay5390 : Numerics.SpanFeatureBounds (atomOwner ⟨5390,by decide⟩) (atomSpan ⟨5390,by decide⟩) (atomLeft ⟨5390,by decide⟩) (atomRight ⟨5390,by decide⟩) := by
  have hs : atomSpan ⟨5390,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5390,by decide⟩ = (⟨29184426089,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5390,by decide⟩ = (⟨57001463,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5390_0_0j0
  · exact n5390_0_0j1
  · exact n5390_0_0j2
  · exact n5390_0_0j3
  · exact n5390_0_0j4
  · exact n5390_0_0j5
  · exact n5390_0_0j6
  · exact n5390_0_0j7
  · exact n5390_0_0j8
  · exact n5390_0_0j9
  · exact n5390_0_0j10
private theorem n5391_0_0j0 : SpanFeatureComponent (atomOwner ⟨5391,by decide⟩) 128 (⟨57001463,88473600,by decide,by decide⟩ : ℚ) (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5391_0_0v (by simp) n5391_0_0t0
private theorem n5391_0_0j1 : SpanFeatureComponent (atomOwner ⟨5391,by decide⟩) 128 (⟨57001463,88473600,by decide,by decide⟩ : ℚ) (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5391_0_0v (by simp) n5391_0_0t1
private theorem n5391_0_0j2 : SpanFeatureComponent (atomOwner ⟨5391,by decide⟩) 128 (⟨57001463,88473600,by decide,by decide⟩ : ℚ) (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5391_0_0v (by simp) n5391_0_0t2
private theorem n5391_0_0j3 : SpanFeatureComponent (atomOwner ⟨5391,by decide⟩) 128 (⟨57001463,88473600,by decide,by decide⟩ : ℚ) (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5391_0_0v (by simp) n5391_0_0t3
private theorem n5391_0_0j5 : SpanFeatureComponent (atomOwner ⟨5391,by decide⟩) 128 (⟨57001463,88473600,by decide,by decide⟩ : ℚ) (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5391_0_0v (by simp) n5391_0_0t5
private theorem n5391_0_0j6 : SpanFeatureComponent (atomOwner ⟨5391,by decide⟩) 128 (⟨57001463,88473600,by decide,by decide⟩ : ℚ) (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5391_0_0v (fun _ => activeSpan128) n5391_0_0t6
private theorem n5391_0_0j7 : SpanFeatureComponent (atomOwner ⟨5391,by decide⟩) 128 (⟨57001463,88473600,by decide,by decide⟩ : ℚ) (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5391_0_0v (by simp) n5391_0_0t7
private theorem n5391_0_0j8 : SpanFeatureComponent (atomOwner ⟨5391,by decide⟩) 128 (⟨57001463,88473600,by decide,by decide⟩ : ℚ) (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5391_0_0v (by simp) n5391_0_0t8
private theorem n5391_0_0j9 : SpanFeatureComponent (atomOwner ⟨5391,by decide⟩) 128 (⟨57001463,88473600,by decide,by decide⟩ : ℚ) (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5391_0_0v (by simp) n5391_0_0t9
private theorem n5391_0_0j4 : SpanFeatureComponent (atomOwner ⟨5391,by decide⟩) 128 (⟨57001463,88473600,by decide,by decide⟩ : ℚ) (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5391_valid endpointValue5392_valid endpointPass5391_4
private theorem n5391_0_0j10 : SpanFeatureComponent (atomOwner ⟨5391,by decide⟩) 128 (⟨57001463,88473600,by decide,by decide⟩ : ℚ) (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5391_valid endpointValue5392_valid endpointPass5391_10
theorem atomReplay5391 : Numerics.SpanFeatureBounds (atomOwner ⟨5391,by decide⟩) (atomSpan ⟨5391,by decide⟩) (atomLeft ⟨5391,by decide⟩) (atomRight ⟨5391,by decide⟩) := by
  have hs : atomSpan ⟨5391,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5391,by decide⟩ = (⟨57001463,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5391,by decide⟩ = (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5391_0_0j0
  · exact n5391_0_0j1
  · exact n5391_0_0j2
  · exact n5391_0_0j3
  · exact n5391_0_0j4
  · exact n5391_0_0j5
  · exact n5391_0_0j6
  · exact n5391_0_0j7
  · exact n5391_0_0j8
  · exact n5391_0_0j9
  · exact n5391_0_0j10
private theorem n5392_0_0j0 : SpanFeatureComponent (atomOwner ⟨5392,by decide⟩) 128 (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5392_0_0v (by simp) n5392_0_0t0
private theorem n5392_0_0j1 : SpanFeatureComponent (atomOwner ⟨5392,by decide⟩) 128 (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5392_0_0v (by simp) n5392_0_0t1
private theorem n5392_0_0j2 : SpanFeatureComponent (atomOwner ⟨5392,by decide⟩) 128 (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5392_0_0v (by simp) n5392_0_0t2
private theorem n5392_0_0j3 : SpanFeatureComponent (atomOwner ⟨5392,by decide⟩) 128 (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5392_0_0v (by simp) n5392_0_0t3
private theorem n5392_0_0j5 : SpanFeatureComponent (atomOwner ⟨5392,by decide⟩) 128 (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5392_0_0v (by simp) n5392_0_0t5
private theorem n5392_0_0j6 : SpanFeatureComponent (atomOwner ⟨5392,by decide⟩) 128 (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5392_0_0v (fun _ => activeSpan128) n5392_0_0t6
private theorem n5392_0_0j7 : SpanFeatureComponent (atomOwner ⟨5392,by decide⟩) 128 (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5392_0_0v (by simp) n5392_0_0t7
private theorem n5392_0_0j8 : SpanFeatureComponent (atomOwner ⟨5392,by decide⟩) 128 (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5392_0_0v (by simp) n5392_0_0t8
private theorem n5392_0_0j9 : SpanFeatureComponent (atomOwner ⟨5392,by decide⟩) 128 (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5392_0_0v (by simp) n5392_0_0t9
private theorem n5392_0_0j4 : SpanFeatureComponent (atomOwner ⟨5392,by decide⟩) 128 (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5392_valid endpointValue5393_valid endpointPass5392_4
private theorem n5392_0_0j10 : SpanFeatureComponent (atomOwner ⟨5392,by decide⟩) 128 (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5392_valid endpointValue5393_valid endpointPass5392_10
theorem atomReplay5392 : Numerics.SpanFeatureBounds (atomOwner ⟨5392,by decide⟩) (atomSpan ⟨5392,by decide⟩) (atomLeft ⟨5392,by decide⟩) (atomRight ⟨5392,by decide⟩) := by
  have hs : atomSpan ⟨5392,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5392,by decide⟩ = (⟨1080928549,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5392,by decide⟩ = (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5392_0_0j0
  · exact n5392_0_0j1
  · exact n5392_0_0j2
  · exact n5392_0_0j3
  · exact n5392_0_0j4
  · exact n5392_0_0j5
  · exact n5392_0_0j6
  · exact n5392_0_0j7
  · exact n5392_0_0j8
  · exact n5392_0_0j9
  · exact n5392_0_0j10
private theorem n5393_0_0j0 : SpanFeatureComponent (atomOwner ⟨5393,by decide⟩) 128 (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5393_0_0v (by simp) n5393_0_0t0
private theorem n5393_0_0j1 : SpanFeatureComponent (atomOwner ⟨5393,by decide⟩) 128 (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5393_0_0v (by simp) n5393_0_0t1
private theorem n5393_0_0j2 : SpanFeatureComponent (atomOwner ⟨5393,by decide⟩) 128 (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5393_0_0v (by simp) n5393_0_0t2
private theorem n5393_0_0j3 : SpanFeatureComponent (atomOwner ⟨5393,by decide⟩) 128 (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5393_0_0v (by simp) n5393_0_0t3
private theorem n5393_0_0j5 : SpanFeatureComponent (atomOwner ⟨5393,by decide⟩) 128 (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5393_0_0v (by simp) n5393_0_0t5
private theorem n5393_0_0j6 : SpanFeatureComponent (atomOwner ⟨5393,by decide⟩) 128 (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5393_0_0v (fun _ => activeSpan128) n5393_0_0t6
private theorem n5393_0_0j7 : SpanFeatureComponent (atomOwner ⟨5393,by decide⟩) 128 (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5393_0_0v (by simp) n5393_0_0t7
private theorem n5393_0_0j8 : SpanFeatureComponent (atomOwner ⟨5393,by decide⟩) 128 (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5393_0_0v (by simp) n5393_0_0t8
private theorem n5393_0_0j9 : SpanFeatureComponent (atomOwner ⟨5393,by decide⟩) 128 (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5393_0_0v (by simp) n5393_0_0t9
private theorem n5393_0_0j4 : SpanFeatureComponent (atomOwner ⟨5393,by decide⟩) 128 (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5393_valid endpointValue5394_valid endpointPass5393_4
private theorem n5393_0_0j10 : SpanFeatureComponent (atomOwner ⟨5393,by decide⟩) 128 (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5393_valid endpointValue5394_valid endpointPass5393_10
theorem atomReplay5393 : Numerics.SpanFeatureBounds (atomOwner ⟨5393,by decide⟩) (atomSpan ⟨5393,by decide⟩) (atomLeft ⟨5393,by decide⟩) (atomRight ⟨5393,by decide⟩) := by
  have hs : atomSpan ⟨5393,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5393,by decide⟩ = (⟨3648173923,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5393,by decide⟩ = (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5393_0_0j0
  · exact n5393_0_0j1
  · exact n5393_0_0j2
  · exact n5393_0_0j3
  · exact n5393_0_0j4
  · exact n5393_0_0j5
  · exact n5393_0_0j6
  · exact n5393_0_0j7
  · exact n5393_0_0j8
  · exact n5393_0_0j9
  · exact n5393_0_0j10
private theorem n5394_0_0j0 : SpanFeatureComponent (atomOwner ⟨5394,by decide⟩) 128 (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) (⟨16890063,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5394_0_0v (by simp) n5394_0_0t0
private theorem n5394_0_0j1 : SpanFeatureComponent (atomOwner ⟨5394,by decide⟩) 128 (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) (⟨16890063,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5394_0_0v (by simp) n5394_0_0t1
private theorem n5394_0_0j2 : SpanFeatureComponent (atomOwner ⟨5394,by decide⟩) 128 (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) (⟨16890063,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5394_0_0v (by simp) n5394_0_0t2
private theorem n5394_0_0j3 : SpanFeatureComponent (atomOwner ⟨5394,by decide⟩) 128 (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) (⟨16890063,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5394_0_0v (by simp) n5394_0_0t3
private theorem n5394_0_0j5 : SpanFeatureComponent (atomOwner ⟨5394,by decide⟩) 128 (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) (⟨16890063,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5394_0_0v (by simp) n5394_0_0t5
private theorem n5394_0_0j6 : SpanFeatureComponent (atomOwner ⟨5394,by decide⟩) 128 (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) (⟨16890063,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5394_0_0v (fun _ => activeSpan128) n5394_0_0t6
private theorem n5394_0_0j7 : SpanFeatureComponent (atomOwner ⟨5394,by decide⟩) 128 (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) (⟨16890063,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5394_0_0v (by simp) n5394_0_0t7
private theorem n5394_0_0j8 : SpanFeatureComponent (atomOwner ⟨5394,by decide⟩) 128 (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) (⟨16890063,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5394_0_0v (by simp) n5394_0_0t8
private theorem n5394_0_0j9 : SpanFeatureComponent (atomOwner ⟨5394,by decide⟩) 128 (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) (⟨16890063,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5394_0_0v (by simp) n5394_0_0t9
private theorem n5394_0_0j4 : SpanFeatureComponent (atomOwner ⟨5394,by decide⟩) 128 (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) (⟨16890063,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5394_valid endpointValue5395_valid endpointPass5394_4
private theorem n5394_0_0j10 : SpanFeatureComponent (atomOwner ⟨5394,by decide⟩) 128 (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) (⟨16890063,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5394_valid endpointValue5395_valid endpointPass5394_10
theorem atomReplay5394 : Numerics.SpanFeatureBounds (atomOwner ⟨5394,by decide⟩) (atomSpan ⟨5394,by decide⟩) (atomLeft ⟨5394,by decide⟩) (atomRight ⟨5394,by decide⟩) := by
  have hs : atomSpan ⟨5394,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5394,by decide⟩ = (⟨29185710733,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5394,by decide⟩ = (⟨16890063,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5394_0_0j0
  · exact n5394_0_0j1
  · exact n5394_0_0j2
  · exact n5394_0_0j3
  · exact n5394_0_0j4
  · exact n5394_0_0j5
  · exact n5394_0_0j6
  · exact n5394_0_0j7
  · exact n5394_0_0j8
  · exact n5394_0_0j9
  · exact n5394_0_0j10
private theorem n5395_0_0j0 : SpanFeatureComponent (atomOwner ⟨5395,by decide⟩) 128 (⟨16890063,26214400,by decide,by decide⟩ : ℚ) (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5395_0_0v (by simp) n5395_0_0t0
private theorem n5395_0_0j1 : SpanFeatureComponent (atomOwner ⟨5395,by decide⟩) 128 (⟨16890063,26214400,by decide,by decide⟩ : ℚ) (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5395_0_0v (by simp) n5395_0_0t1
private theorem n5395_0_0j2 : SpanFeatureComponent (atomOwner ⟨5395,by decide⟩) 128 (⟨16890063,26214400,by decide,by decide⟩ : ℚ) (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5395_0_0v (by simp) n5395_0_0t2
private theorem n5395_0_0j3 : SpanFeatureComponent (atomOwner ⟨5395,by decide⟩) 128 (⟨16890063,26214400,by decide,by decide⟩ : ℚ) (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5395_0_0v (by simp) n5395_0_0t3
private theorem n5395_0_0j5 : SpanFeatureComponent (atomOwner ⟨5395,by decide⟩) 128 (⟨16890063,26214400,by decide,by decide⟩ : ℚ) (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5395_0_0v (by simp) n5395_0_0t5
private theorem n5395_0_0j6 : SpanFeatureComponent (atomOwner ⟨5395,by decide⟩) 128 (⟨16890063,26214400,by decide,by decide⟩ : ℚ) (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5395_0_0v (fun _ => activeSpan128) n5395_0_0t6
private theorem n5395_0_0j7 : SpanFeatureComponent (atomOwner ⟨5395,by decide⟩) 128 (⟨16890063,26214400,by decide,by decide⟩ : ℚ) (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5395_0_0v (by simp) n5395_0_0t7
private theorem n5395_0_0j8 : SpanFeatureComponent (atomOwner ⟨5395,by decide⟩) 128 (⟨16890063,26214400,by decide,by decide⟩ : ℚ) (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5395_0_0v (by simp) n5395_0_0t8
private theorem n5395_0_0j9 : SpanFeatureComponent (atomOwner ⟨5395,by decide⟩) 128 (⟨16890063,26214400,by decide,by decide⟩ : ℚ) (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5395_0_0v (by simp) n5395_0_0t9
private theorem n5395_0_0j4 : SpanFeatureComponent (atomOwner ⟨5395,by decide⟩) 128 (⟨16890063,26214400,by decide,by decide⟩ : ℚ) (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5395_valid endpointValue5396_valid endpointPass5395_4
private theorem n5395_0_0j10 : SpanFeatureComponent (atomOwner ⟨5395,by decide⟩) 128 (⟨16890063,26214400,by decide,by decide⟩ : ℚ) (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5395_valid endpointValue5396_valid endpointPass5395_10
theorem atomReplay5395 : Numerics.SpanFeatureBounds (atomOwner ⟨5395,by decide⟩) (atomSpan ⟨5395,by decide⟩) (atomLeft ⟨5395,by decide⟩) (atomRight ⟨5395,by decide⟩) := by
  have hs : atomSpan ⟨5395,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5395,by decide⟩ = (⟨16890063,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5395,by decide⟩ = (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5395_0_0j0
  · exact n5395_0_0j1
  · exact n5395_0_0j2
  · exact n5395_0_0j3
  · exact n5395_0_0j4
  · exact n5395_0_0j5
  · exact n5395_0_0j6
  · exact n5395_0_0j7
  · exact n5395_0_0j8
  · exact n5395_0_0j9
  · exact n5395_0_0j10
private theorem n5396_0_0j0 : SpanFeatureComponent (atomOwner ⟨5396,by decide⟩) 128 (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5396_0_0v (by simp) n5396_0_0t0
private theorem n5396_0_0j1 : SpanFeatureComponent (atomOwner ⟨5396,by decide⟩) 128 (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5396_0_0v (by simp) n5396_0_0t1
private theorem n5396_0_0j2 : SpanFeatureComponent (atomOwner ⟨5396,by decide⟩) 128 (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5396_0_0v (by simp) n5396_0_0t2
private theorem n5396_0_0j3 : SpanFeatureComponent (atomOwner ⟨5396,by decide⟩) 128 (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5396_0_0v (by simp) n5396_0_0t3
private theorem n5396_0_0j5 : SpanFeatureComponent (atomOwner ⟨5396,by decide⟩) 128 (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5396_0_0v (by simp) n5396_0_0t5
private theorem n5396_0_0j6 : SpanFeatureComponent (atomOwner ⟨5396,by decide⟩) 128 (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5396_0_0v (fun _ => activeSpan128) n5396_0_0t6
private theorem n5396_0_0j7 : SpanFeatureComponent (atomOwner ⟨5396,by decide⟩) 128 (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5396_0_0v (by simp) n5396_0_0t7
private theorem n5396_0_0j8 : SpanFeatureComponent (atomOwner ⟨5396,by decide⟩) 128 (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5396_0_0v (by simp) n5396_0_0t8
private theorem n5396_0_0j9 : SpanFeatureComponent (atomOwner ⟨5396,by decide⟩) 128 (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5396_0_0v (by simp) n5396_0_0t9
private theorem n5396_0_0j4 : SpanFeatureComponent (atomOwner ⟨5396,by decide⟩) 128 (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5396_valid endpointValue5397_valid endpointPass5396_4
private theorem n5396_0_0j10 : SpanFeatureComponent (atomOwner ⟨5396,by decide⟩) 128 (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5396_valid endpointValue5397_valid endpointPass5396_10
theorem atomReplay5396 : Numerics.SpanFeatureBounds (atomOwner ⟨5396,by decide⟩) (atomSpan ⟨5396,by decide⟩) (atomLeft ⟨5396,by decide⟩) (atomRight ⟨5396,by decide⟩) := by
  have hs : atomSpan ⟨5396,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5396,by decide⟩ = (⟨29186345771,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5396,by decide⟩ = (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5396_0_0j0
  · exact n5396_0_0j1
  · exact n5396_0_0j2
  · exact n5396_0_0j3
  · exact n5396_0_0j4
  · exact n5396_0_0j5
  · exact n5396_0_0j6
  · exact n5396_0_0j7
  · exact n5396_0_0j8
  · exact n5396_0_0j9
  · exact n5396_0_0j10
private theorem n5397_0_0j0 : SpanFeatureComponent (atomOwner ⟨5397,by decide⟩) 128 (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5397_0_0v (by simp) n5397_0_0t0
private theorem n5397_0_0j1 : SpanFeatureComponent (atomOwner ⟨5397,by decide⟩) 128 (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5397_0_0v (by simp) n5397_0_0t1
private theorem n5397_0_0j2 : SpanFeatureComponent (atomOwner ⟨5397,by decide⟩) 128 (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5397_0_0v (by simp) n5397_0_0t2
private theorem n5397_0_0j3 : SpanFeatureComponent (atomOwner ⟨5397,by decide⟩) 128 (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5397_0_0v (by simp) n5397_0_0t3
private theorem n5397_0_0j5 : SpanFeatureComponent (atomOwner ⟨5397,by decide⟩) 128 (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5397_0_0v (by simp) n5397_0_0t5
private theorem n5397_0_0j6 : SpanFeatureComponent (atomOwner ⟨5397,by decide⟩) 128 (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5397_0_0v (fun _ => activeSpan128) n5397_0_0t6
private theorem n5397_0_0j7 : SpanFeatureComponent (atomOwner ⟨5397,by decide⟩) 128 (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5397_0_0v (by simp) n5397_0_0t7
private theorem n5397_0_0j8 : SpanFeatureComponent (atomOwner ⟨5397,by decide⟩) 128 (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5397_0_0v (by simp) n5397_0_0t8
private theorem n5397_0_0j9 : SpanFeatureComponent (atomOwner ⟨5397,by decide⟩) 128 (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5397_0_0v (by simp) n5397_0_0t9
private theorem n5397_0_0j4 : SpanFeatureComponent (atomOwner ⟨5397,by decide⟩) 128 (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5397_valid endpointValue5398_valid endpointPass5397_4
private theorem n5397_0_0j10 : SpanFeatureComponent (atomOwner ⟨5397,by decide⟩) 128 (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5397_valid endpointValue5398_valid endpointPass5397_10
theorem atomReplay5397 : Numerics.SpanFeatureBounds (atomOwner ⟨5397,by decide⟩) (atomSpan ⟨5397,by decide⟩) (atomLeft ⟨5397,by decide⟩) (atomRight ⟨5397,by decide⟩) := by
  have hs : atomSpan ⟨5397,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5397,by decide⟩ = (⟨3648332681,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5397,by decide⟩ = (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5397_0_0j0
  · exact n5397_0_0j1
  · exact n5397_0_0j2
  · exact n5397_0_0j3
  · exact n5397_0_0j4
  · exact n5397_0_0j5
  · exact n5397_0_0j6
  · exact n5397_0_0j7
  · exact n5397_0_0j8
  · exact n5397_0_0j9
  · exact n5397_0_0j10
private theorem n5398_0_0j0 : SpanFeatureComponent (atomOwner ⟨5398,by decide⟩) 128 (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) (⟨7125803,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5398_0_0v (by simp) n5398_0_0t0
private theorem n5398_0_0j1 : SpanFeatureComponent (atomOwner ⟨5398,by decide⟩) 128 (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) (⟨7125803,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5398_0_0v (by simp) n5398_0_0t1
private theorem n5398_0_0j2 : SpanFeatureComponent (atomOwner ⟨5398,by decide⟩) 128 (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) (⟨7125803,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5398_0_0v (by simp) n5398_0_0t2
private theorem n5398_0_0j3 : SpanFeatureComponent (atomOwner ⟨5398,by decide⟩) 128 (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) (⟨7125803,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5398_0_0v (by simp) n5398_0_0t3
private theorem n5398_0_0j5 : SpanFeatureComponent (atomOwner ⟨5398,by decide⟩) 128 (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) (⟨7125803,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5398_0_0v (by simp) n5398_0_0t5
private theorem n5398_0_0j6 : SpanFeatureComponent (atomOwner ⟨5398,by decide⟩) 128 (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) (⟨7125803,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5398_0_0v (fun _ => activeSpan128) n5398_0_0t6
private theorem n5398_0_0j7 : SpanFeatureComponent (atomOwner ⟨5398,by decide⟩) 128 (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) (⟨7125803,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5398_0_0v (by simp) n5398_0_0t7
private theorem n5398_0_0j8 : SpanFeatureComponent (atomOwner ⟨5398,by decide⟩) 128 (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) (⟨7125803,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5398_0_0v (by simp) n5398_0_0t8
private theorem n5398_0_0j9 : SpanFeatureComponent (atomOwner ⟨5398,by decide⟩) 128 (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) (⟨7125803,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5398_0_0v (by simp) n5398_0_0t9
private theorem n5398_0_0j4 : SpanFeatureComponent (atomOwner ⟨5398,by decide⟩) 128 (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) (⟨7125803,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5398_valid endpointValue5399_valid endpointPass5398_4
private theorem n5398_0_0j10 : SpanFeatureComponent (atomOwner ⟨5398,by decide⟩) 128 (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) (⟨7125803,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5398_valid endpointValue5399_valid endpointPass5398_10
theorem atomReplay5398 : Numerics.SpanFeatureBounds (atomOwner ⟨5398,by decide⟩) (atomSpan ⟨5398,by decide⟩) (atomLeft ⟨5398,by decide⟩) (atomRight ⟨5398,by decide⟩) := by
  have hs : atomSpan ⟨5398,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5398,by decide⟩ = (⟨1080999107,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5398,by decide⟩ = (⟨7125803,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5398_0_0j0
  · exact n5398_0_0j1
  · exact n5398_0_0j2
  · exact n5398_0_0j3
  · exact n5398_0_0j4
  · exact n5398_0_0j5
  · exact n5398_0_0j6
  · exact n5398_0_0j7
  · exact n5398_0_0j8
  · exact n5398_0_0j9
  · exact n5398_0_0j10
private theorem n5399_0_0j0 : SpanFeatureComponent (atomOwner ⟨5399,by decide⟩) 128 (⟨7125803,11059200,by decide,by decide⟩ : ℚ) (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5399_0_0v (by simp) n5399_0_0t0
private theorem n5399_0_0j1 : SpanFeatureComponent (atomOwner ⟨5399,by decide⟩) 128 (⟨7125803,11059200,by decide,by decide⟩ : ℚ) (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5399_0_0v (by simp) n5399_0_0t1
private theorem n5399_0_0j2 : SpanFeatureComponent (atomOwner ⟨5399,by decide⟩) 128 (⟨7125803,11059200,by decide,by decide⟩ : ℚ) (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5399_0_0v (by simp) n5399_0_0t2
private theorem n5399_0_0j3 : SpanFeatureComponent (atomOwner ⟨5399,by decide⟩) 128 (⟨7125803,11059200,by decide,by decide⟩ : ℚ) (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5399_0_0v (by simp) n5399_0_0t3
private theorem n5399_0_0j5 : SpanFeatureComponent (atomOwner ⟨5399,by decide⟩) 128 (⟨7125803,11059200,by decide,by decide⟩ : ℚ) (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5399_0_0v (by simp) n5399_0_0t5
private theorem n5399_0_0j6 : SpanFeatureComponent (atomOwner ⟨5399,by decide⟩) 128 (⟨7125803,11059200,by decide,by decide⟩ : ℚ) (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5399_0_0v (fun _ => activeSpan128) n5399_0_0t6
private theorem n5399_0_0j7 : SpanFeatureComponent (atomOwner ⟨5399,by decide⟩) 128 (⟨7125803,11059200,by decide,by decide⟩ : ℚ) (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5399_0_0v (by simp) n5399_0_0t7
private theorem n5399_0_0j8 : SpanFeatureComponent (atomOwner ⟨5399,by decide⟩) 128 (⟨7125803,11059200,by decide,by decide⟩ : ℚ) (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5399_0_0v (by simp) n5399_0_0t8
private theorem n5399_0_0j9 : SpanFeatureComponent (atomOwner ⟨5399,by decide⟩) 128 (⟨7125803,11059200,by decide,by decide⟩ : ℚ) (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5399_0_0v (by simp) n5399_0_0t9
private theorem n5399_0_0j4 : SpanFeatureComponent (atomOwner ⟨5399,by decide⟩) 128 (⟨7125803,11059200,by decide,by decide⟩ : ℚ) (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5399_valid endpointValue5400_valid endpointPass5399_4
private theorem n5399_0_0j10 : SpanFeatureComponent (atomOwner ⟨5399,by decide⟩) 128 (⟨7125803,11059200,by decide,by decide⟩ : ℚ) (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5399_valid endpointValue5400_valid endpointPass5399_10
theorem atomReplay5399 : Numerics.SpanFeatureBounds (atomOwner ⟨5399,by decide⟩) (atomSpan ⟨5399,by decide⟩) (atomLeft ⟨5399,by decide⟩) (atomRight ⟨5399,by decide⟩) := by
  have hs : atomSpan ⟨5399,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5399,by decide⟩ = (⟨7125803,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5399,by decide⟩ = (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5399_0_0j0
  · exact n5399_0_0j1
  · exact n5399_0_0j2
  · exact n5399_0_0j3
  · exact n5399_0_0j4
  · exact n5399_0_0j5
  · exact n5399_0_0j6
  · exact n5399_0_0j7
  · exact n5399_0_0j8
  · exact n5399_0_0j9
  · exact n5399_0_0j10
private theorem n5400_0_0j0 : SpanFeatureComponent (atomOwner ⟨5400,by decide⟩) 128 (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) (⟨135129221,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5400_0_0v (by simp) n5400_0_0t0
private theorem n5400_0_0j1 : SpanFeatureComponent (atomOwner ⟨5400,by decide⟩) 128 (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) (⟨135129221,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5400_0_0v (by simp) n5400_0_0t1
private theorem n5400_0_0j2 : SpanFeatureComponent (atomOwner ⟨5400,by decide⟩) 128 (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) (⟨135129221,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5400_0_0v (by simp) n5400_0_0t2
private theorem n5400_0_0j3 : SpanFeatureComponent (atomOwner ⟨5400,by decide⟩) 128 (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) (⟨135129221,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5400_0_0v (by simp) n5400_0_0t3
private theorem n5400_0_0j5 : SpanFeatureComponent (atomOwner ⟨5400,by decide⟩) 128 (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) (⟨135129221,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5400_0_0v (by simp) n5400_0_0t5
private theorem n5400_0_0j6 : SpanFeatureComponent (atomOwner ⟨5400,by decide⟩) 128 (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) (⟨135129221,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5400_0_0v (fun _ => activeSpan128) n5400_0_0t6
private theorem n5400_0_0j7 : SpanFeatureComponent (atomOwner ⟨5400,by decide⟩) 128 (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) (⟨135129221,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5400_0_0v (by simp) n5400_0_0t7
private theorem n5400_0_0j8 : SpanFeatureComponent (atomOwner ⟨5400,by decide⟩) 128 (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) (⟨135129221,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5400_0_0v (by simp) n5400_0_0t8
private theorem n5400_0_0j9 : SpanFeatureComponent (atomOwner ⟨5400,by decide⟩) 128 (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) (⟨135129221,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5400_0_0v (by simp) n5400_0_0t9
private theorem n5400_0_0j4 : SpanFeatureComponent (atomOwner ⟨5400,by decide⟩) 128 (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) (⟨135129221,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5400_valid endpointValue5401_valid endpointPass5400_4
private theorem n5400_0_0j10 : SpanFeatureComponent (atomOwner ⟨5400,by decide⟩) 128 (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) (⟨135129221,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5400_valid endpointValue5401_valid endpointPass5400_10
theorem atomReplay5400 : Numerics.SpanFeatureBounds (atomOwner ⟨5400,by decide⟩) (atomSpan ⟨5400,by decide⟩) (atomLeft ⟨5400,by decide⟩) (atomRight ⟨5400,by decide⟩) := by
  have hs : atomSpan ⟨5400,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5400,by decide⟩ = (⟨29187601039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5400,by decide⟩ = (⟨135129221,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5400_0_0j0
  · exact n5400_0_0j1
  · exact n5400_0_0j2
  · exact n5400_0_0j3
  · exact n5400_0_0j4
  · exact n5400_0_0j5
  · exact n5400_0_0j6
  · exact n5400_0_0j7
  · exact n5400_0_0j8
  · exact n5400_0_0j9
  · exact n5400_0_0j10
private theorem n5401_0_0j0 : SpanFeatureComponent (atomOwner ⟨5401,by decide⟩) 128 (⟨135129221,209715200,by decide,by decide⟩ : ℚ) (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5401_0_0v (by simp) n5401_0_0t0
private theorem n5401_0_0j1 : SpanFeatureComponent (atomOwner ⟨5401,by decide⟩) 128 (⟨135129221,209715200,by decide,by decide⟩ : ℚ) (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5401_0_0v (by simp) n5401_0_0t1
private theorem n5401_0_0j2 : SpanFeatureComponent (atomOwner ⟨5401,by decide⟩) 128 (⟨135129221,209715200,by decide,by decide⟩ : ℚ) (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5401_0_0v (by simp) n5401_0_0t2
private theorem n5401_0_0j3 : SpanFeatureComponent (atomOwner ⟨5401,by decide⟩) 128 (⟨135129221,209715200,by decide,by decide⟩ : ℚ) (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5401_0_0v (by simp) n5401_0_0t3
private theorem n5401_0_0j5 : SpanFeatureComponent (atomOwner ⟨5401,by decide⟩) 128 (⟨135129221,209715200,by decide,by decide⟩ : ℚ) (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5401_0_0v (by simp) n5401_0_0t5
private theorem n5401_0_0j6 : SpanFeatureComponent (atomOwner ⟨5401,by decide⟩) 128 (⟨135129221,209715200,by decide,by decide⟩ : ℚ) (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5401_0_0v (fun _ => activeSpan128) n5401_0_0t6
private theorem n5401_0_0j7 : SpanFeatureComponent (atomOwner ⟨5401,by decide⟩) 128 (⟨135129221,209715200,by decide,by decide⟩ : ℚ) (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5401_0_0v (by simp) n5401_0_0t7
private theorem n5401_0_0j8 : SpanFeatureComponent (atomOwner ⟨5401,by decide⟩) 128 (⟨135129221,209715200,by decide,by decide⟩ : ℚ) (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5401_0_0v (by simp) n5401_0_0t8
private theorem n5401_0_0j9 : SpanFeatureComponent (atomOwner ⟨5401,by decide⟩) 128 (⟨135129221,209715200,by decide,by decide⟩ : ℚ) (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5401_0_0v (by simp) n5401_0_0t9
private theorem n5401_0_0j4 : SpanFeatureComponent (atomOwner ⟨5401,by decide⟩) 128 (⟨135129221,209715200,by decide,by decide⟩ : ℚ) (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5401_valid endpointValue5402_valid endpointPass5401_4
private theorem n5401_0_0j10 : SpanFeatureComponent (atomOwner ⟨5401,by decide⟩) 128 (⟨135129221,209715200,by decide,by decide⟩ : ℚ) (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5401_valid endpointValue5402_valid endpointPass5401_10
theorem atomReplay5401 : Numerics.SpanFeatureBounds (atomOwner ⟨5401,by decide⟩) (atomSpan ⟨5401,by decide⟩) (atomLeft ⟨5401,by decide⟩) (atomRight ⟨5401,by decide⟩) := by
  have hs : atomSpan ⟨5401,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5401,by decide⟩ = (⟨135129221,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5401,by decide⟩ = (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5401_0_0j0
  · exact n5401_0_0j1
  · exact n5401_0_0j2
  · exact n5401_0_0j3
  · exact n5401_0_0j4
  · exact n5401_0_0j5
  · exact n5401_0_0j6
  · exact n5401_0_0j7
  · exact n5401_0_0j8
  · exact n5401_0_0j9
  · exact n5401_0_0j10
private theorem n5402_0_0j0 : SpanFeatureComponent (atomOwner ⟨5402,by decide⟩) 128 (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) (⟨456070771,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5402_0_0v (by simp) n5402_0_0t0
private theorem n5402_0_0j1 : SpanFeatureComponent (atomOwner ⟨5402,by decide⟩) 128 (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) (⟨456070771,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5402_0_0v (by simp) n5402_0_0t1
private theorem n5402_0_0j2 : SpanFeatureComponent (atomOwner ⟨5402,by decide⟩) 128 (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) (⟨456070771,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5402_0_0v (by simp) n5402_0_0t2
private theorem n5402_0_0j3 : SpanFeatureComponent (atomOwner ⟨5402,by decide⟩) 128 (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) (⟨456070771,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5402_0_0v (by simp) n5402_0_0t3
private theorem n5402_0_0j5 : SpanFeatureComponent (atomOwner ⟨5402,by decide⟩) 128 (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) (⟨456070771,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5402_0_0v (by simp) n5402_0_0t5
private theorem n5402_0_0j6 : SpanFeatureComponent (atomOwner ⟨5402,by decide⟩) 128 (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) (⟨456070771,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5402_0_0v (fun _ => activeSpan128) n5402_0_0t6
private theorem n5402_0_0j7 : SpanFeatureComponent (atomOwner ⟨5402,by decide⟩) 128 (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) (⟨456070771,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5402_0_0v (by simp) n5402_0_0t7
private theorem n5402_0_0j8 : SpanFeatureComponent (atomOwner ⟨5402,by decide⟩) 128 (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) (⟨456070771,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5402_0_0v (by simp) n5402_0_0t8
private theorem n5402_0_0j9 : SpanFeatureComponent (atomOwner ⟨5402,by decide⟩) 128 (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) (⟨456070771,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5402_0_0v (by simp) n5402_0_0t9
private theorem n5402_0_0j4 : SpanFeatureComponent (atomOwner ⟨5402,by decide⟩) 128 (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) (⟨456070771,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5402_valid endpointValue5403_valid endpointPass5402_4
private theorem n5402_0_0j10 : SpanFeatureComponent (atomOwner ⟨5402,by decide⟩) 128 (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) (⟨456070771,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5402_valid endpointValue5403_valid endpointPass5402_10
theorem atomReplay5402 : Numerics.SpanFeatureBounds (atomOwner ⟨5402,by decide⟩) (atomSpan ⟨5402,by decide⟩) (atomLeft ⟨5402,by decide⟩) (atomRight ⟨5402,by decide⟩) := by
  have hs : atomSpan ⟨5402,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5402,by decide⟩ = (⟨29188221173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5402,by decide⟩ = (⟨456070771,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5402_0_0j0
  · exact n5402_0_0j1
  · exact n5402_0_0j2
  · exact n5402_0_0j3
  · exact n5402_0_0j4
  · exact n5402_0_0j5
  · exact n5402_0_0j6
  · exact n5402_0_0j7
  · exact n5402_0_0j8
  · exact n5402_0_0j9
  · exact n5402_0_0j10
private theorem n5403_0_0j0 : SpanFeatureComponent (atomOwner ⟨5403,by decide⟩) 128 (⟨456070771,707788800,by decide,by decide⟩ : ℚ) (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5403_0_0v (by simp) n5403_0_0t0
private theorem n5403_0_0j1 : SpanFeatureComponent (atomOwner ⟨5403,by decide⟩) 128 (⟨456070771,707788800,by decide,by decide⟩ : ℚ) (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5403_0_0v (by simp) n5403_0_0t1
private theorem n5403_0_0j2 : SpanFeatureComponent (atomOwner ⟨5403,by decide⟩) 128 (⟨456070771,707788800,by decide,by decide⟩ : ℚ) (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5403_0_0v (by simp) n5403_0_0t2
private theorem n5403_0_0j3 : SpanFeatureComponent (atomOwner ⟨5403,by decide⟩) 128 (⟨456070771,707788800,by decide,by decide⟩ : ℚ) (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5403_0_0v (by simp) n5403_0_0t3
private theorem n5403_0_0j5 : SpanFeatureComponent (atomOwner ⟨5403,by decide⟩) 128 (⟨456070771,707788800,by decide,by decide⟩ : ℚ) (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5403_0_0v (by simp) n5403_0_0t5
private theorem n5403_0_0j6 : SpanFeatureComponent (atomOwner ⟨5403,by decide⟩) 128 (⟨456070771,707788800,by decide,by decide⟩ : ℚ) (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5403_0_0v (fun _ => activeSpan128) n5403_0_0t6
private theorem n5403_0_0j7 : SpanFeatureComponent (atomOwner ⟨5403,by decide⟩) 128 (⟨456070771,707788800,by decide,by decide⟩ : ℚ) (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5403_0_0v (by simp) n5403_0_0t7
private theorem n5403_0_0j8 : SpanFeatureComponent (atomOwner ⟨5403,by decide⟩) 128 (⟨456070771,707788800,by decide,by decide⟩ : ℚ) (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5403_0_0v (by simp) n5403_0_0t8
private theorem n5403_0_0j9 : SpanFeatureComponent (atomOwner ⟨5403,by decide⟩) 128 (⟨456070771,707788800,by decide,by decide⟩ : ℚ) (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5403_0_0v (by simp) n5403_0_0t9
private theorem n5403_0_0j4 : SpanFeatureComponent (atomOwner ⟨5403,by decide⟩) 128 (⟨456070771,707788800,by decide,by decide⟩ : ℚ) (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5403_valid endpointValue5404_valid endpointPass5403_4
private theorem n5403_0_0j10 : SpanFeatureComponent (atomOwner ⟨5403,by decide⟩) 128 (⟨456070771,707788800,by decide,by decide⟩ : ℚ) (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5403_valid endpointValue5404_valid endpointPass5403_10
theorem atomReplay5403 : Numerics.SpanFeatureBounds (atomOwner ⟨5403,by decide⟩) (atomSpan ⟨5403,by decide⟩) (atomLeft ⟨5403,by decide⟩) (atomRight ⟨5403,by decide⟩) := by
  have hs : atomSpan ⟨5403,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5403,by decide⟩ = (⟨456070771,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5403,by decide⟩ = (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5403_0_0j0
  · exact n5403_0_0j1
  · exact n5403_0_0j2
  · exact n5403_0_0j3
  · exact n5403_0_0j4
  · exact n5403_0_0j5
  · exact n5403_0_0j6
  · exact n5403_0_0j7
  · exact n5403_0_0j8
  · exact n5403_0_0j9
  · exact n5403_0_0j10
private theorem n5404_0_0j0 : SpanFeatureComponent (atomOwner ⟨5404,by decide⟩) 128 (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5404_0_0v (by simp) n5404_0_0t0
private theorem n5404_0_0j1 : SpanFeatureComponent (atomOwner ⟨5404,by decide⟩) 128 (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5404_0_0v (by simp) n5404_0_0t1
private theorem n5404_0_0j2 : SpanFeatureComponent (atomOwner ⟨5404,by decide⟩) 128 (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5404_0_0v (by simp) n5404_0_0t2
private theorem n5404_0_0j3 : SpanFeatureComponent (atomOwner ⟨5404,by decide⟩) 128 (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5404_0_0v (by simp) n5404_0_0t3
private theorem n5404_0_0j5 : SpanFeatureComponent (atomOwner ⟨5404,by decide⟩) 128 (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5404_0_0v (by simp) n5404_0_0t5
private theorem n5404_0_0j6 : SpanFeatureComponent (atomOwner ⟨5404,by decide⟩) 128 (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5404_0_0v (fun _ => activeSpan128) n5404_0_0t6
private theorem n5404_0_0j7 : SpanFeatureComponent (atomOwner ⟨5404,by decide⟩) 128 (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5404_0_0v (by simp) n5404_0_0t7
private theorem n5404_0_0j8 : SpanFeatureComponent (atomOwner ⟨5404,by decide⟩) 128 (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5404_0_0v (by simp) n5404_0_0t8
private theorem n5404_0_0j9 : SpanFeatureComponent (atomOwner ⟨5404,by decide⟩) 128 (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5404_0_0v (by simp) n5404_0_0t9
private theorem n5404_0_0j4 : SpanFeatureComponent (atomOwner ⟨5404,by decide⟩) 128 (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5404_valid endpointValue5405_valid endpointPass5404_4
private theorem n5404_0_0j10 : SpanFeatureComponent (atomOwner ⟨5404,by decide⟩) 128 (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5404_valid endpointValue5405_valid endpointPass5404_10
theorem atomReplay5404 : Numerics.SpanFeatureBounds (atomOwner ⟨5404,by decide⟩) (atomSpan ⟨5404,by decide⟩) (atomLeft ⟨5404,by decide⟩) (atomRight ⟨5404,by decide⟩) := by
  have hs : atomSpan ⟨5404,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5404,by decide⟩ = (⟨1081068009,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5404,by decide⟩ = (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5404_0_0j0
  · exact n5404_0_0j1
  · exact n5404_0_0j2
  · exact n5404_0_0j3
  · exact n5404_0_0j4
  · exact n5404_0_0j5
  · exact n5404_0_0j6
  · exact n5404_0_0j7
  · exact n5404_0_0j8
  · exact n5404_0_0j9
  · exact n5404_0_0j10
private theorem n5405_0_0j0 : SpanFeatureComponent (atomOwner ⟨5405,by decide⟩) 128 (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5405_0_0v (by simp) n5405_0_0t0
private theorem n5405_0_0j1 : SpanFeatureComponent (atomOwner ⟨5405,by decide⟩) 128 (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5405_0_0v (by simp) n5405_0_0t1
private theorem n5405_0_0j2 : SpanFeatureComponent (atomOwner ⟨5405,by decide⟩) 128 (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5405_0_0v (by simp) n5405_0_0t2
private theorem n5405_0_0j3 : SpanFeatureComponent (atomOwner ⟨5405,by decide⟩) 128 (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5405_0_0v (by simp) n5405_0_0t3
private theorem n5405_0_0j5 : SpanFeatureComponent (atomOwner ⟨5405,by decide⟩) 128 (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5405_0_0v (by simp) n5405_0_0t5
private theorem n5405_0_0j6 : SpanFeatureComponent (atomOwner ⟨5405,by decide⟩) 128 (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5405_0_0v (fun _ => activeSpan128) n5405_0_0t6
private theorem n5405_0_0j7 : SpanFeatureComponent (atomOwner ⟨5405,by decide⟩) 128 (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5405_0_0v (by simp) n5405_0_0t7
private theorem n5405_0_0j8 : SpanFeatureComponent (atomOwner ⟨5405,by decide⟩) 128 (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5405_0_0v (by simp) n5405_0_0t8
private theorem n5405_0_0j9 : SpanFeatureComponent (atomOwner ⟨5405,by decide⟩) 128 (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5405_0_0v (by simp) n5405_0_0t9
private theorem n5405_0_0j4 : SpanFeatureComponent (atomOwner ⟨5405,by decide⟩) 128 (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5405_valid endpointValue5406_valid endpointPass5405_4
private theorem n5405_0_0j10 : SpanFeatureComponent (atomOwner ⟨5405,by decide⟩) 128 (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5405_valid endpointValue5406_valid endpointPass5405_10
theorem atomReplay5405 : Numerics.SpanFeatureBounds (atomOwner ⟨5405,by decide⟩) (atomSpan ⟨5405,by decide⟩) (atomLeft ⟨5405,by decide⟩) (atomRight ⟨5405,by decide⟩) := by
  have hs : atomSpan ⟨5405,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5405,by decide⟩ = (⟨3648642733,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5405,by decide⟩ = (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5405_0_0j0
  · exact n5405_0_0j1
  · exact n5405_0_0j2
  · exact n5405_0_0j3
  · exact n5405_0_0j4
  · exact n5405_0_0j5
  · exact n5405_0_0j6
  · exact n5405_0_0j7
  · exact n5405_0_0j8
  · exact n5405_0_0j9
  · exact n5405_0_0j10
private theorem n5406_0_0j0 : SpanFeatureComponent (atomOwner ⟨5406,by decide⟩) 128 (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) (⟨2111527,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5406_0_0v (by simp) n5406_0_0t0
private theorem n5406_0_0j1 : SpanFeatureComponent (atomOwner ⟨5406,by decide⟩) 128 (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) (⟨2111527,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5406_0_0v (by simp) n5406_0_0t1
private theorem n5406_0_0j2 : SpanFeatureComponent (atomOwner ⟨5406,by decide⟩) 128 (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) (⟨2111527,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5406_0_0v (by simp) n5406_0_0t2
private theorem n5406_0_0j3 : SpanFeatureComponent (atomOwner ⟨5406,by decide⟩) 128 (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) (⟨2111527,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5406_0_0v (by simp) n5406_0_0t3
private theorem n5406_0_0j5 : SpanFeatureComponent (atomOwner ⟨5406,by decide⟩) 128 (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) (⟨2111527,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5406_0_0v (by simp) n5406_0_0t5
private theorem n5406_0_0j6 : SpanFeatureComponent (atomOwner ⟨5406,by decide⟩) 128 (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) (⟨2111527,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5406_0_0v (fun _ => activeSpan128) n5406_0_0t6
private theorem n5406_0_0j7 : SpanFeatureComponent (atomOwner ⟨5406,by decide⟩) 128 (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) (⟨2111527,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5406_0_0v (by simp) n5406_0_0t7
private theorem n5406_0_0j8 : SpanFeatureComponent (atomOwner ⟨5406,by decide⟩) 128 (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) (⟨2111527,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5406_0_0v (by simp) n5406_0_0t8
private theorem n5406_0_0j9 : SpanFeatureComponent (atomOwner ⟨5406,by decide⟩) 128 (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) (⟨2111527,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5406_0_0v (by simp) n5406_0_0t9
private theorem n5406_0_0j4 : SpanFeatureComponent (atomOwner ⟨5406,by decide⟩) 128 (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) (⟨2111527,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5406_valid endpointValue5407_valid endpointPass5406_4
private theorem n5406_0_0j10 : SpanFeatureComponent (atomOwner ⟨5406,by decide⟩) 128 (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) (⟨2111527,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5406_valid endpointValue5407_valid endpointPass5406_10
theorem atomReplay5406 : Numerics.SpanFeatureBounds (atomOwner ⟨5406,by decide⟩) (atomSpan ⟨5406,by decide⟩) (atomLeft ⟨5406,by decide⟩) (atomRight ⟨5406,by decide⟩) := by
  have hs : atomSpan ⟨5406,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5406,by decide⟩ = (⟨29189446201,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5406,by decide⟩ = (⟨2111527,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5406_0_0j0
  · exact n5406_0_0j1
  · exact n5406_0_0j2
  · exact n5406_0_0j3
  · exact n5406_0_0j4
  · exact n5406_0_0j5
  · exact n5406_0_0j6
  · exact n5406_0_0j7
  · exact n5406_0_0j8
  · exact n5406_0_0j9
  · exact n5406_0_0j10
private theorem n5407_0_0j0 : SpanFeatureComponent (atomOwner ⟨5407,by decide⟩) 128 (⟨2111527,3276800,by decide,by decide⟩ : ℚ) (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5407_0_0v (by simp) n5407_0_0t0
private theorem n5407_0_0j1 : SpanFeatureComponent (atomOwner ⟨5407,by decide⟩) 128 (⟨2111527,3276800,by decide,by decide⟩ : ℚ) (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5407_0_0v (by simp) n5407_0_0t1
private theorem n5407_0_0j2 : SpanFeatureComponent (atomOwner ⟨5407,by decide⟩) 128 (⟨2111527,3276800,by decide,by decide⟩ : ℚ) (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5407_0_0v (by simp) n5407_0_0t2
private theorem n5407_0_0j3 : SpanFeatureComponent (atomOwner ⟨5407,by decide⟩) 128 (⟨2111527,3276800,by decide,by decide⟩ : ℚ) (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5407_0_0v (by simp) n5407_0_0t3
private theorem n5407_0_0j5 : SpanFeatureComponent (atomOwner ⟨5407,by decide⟩) 128 (⟨2111527,3276800,by decide,by decide⟩ : ℚ) (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5407_0_0v (by simp) n5407_0_0t5
private theorem n5407_0_0j6 : SpanFeatureComponent (atomOwner ⟨5407,by decide⟩) 128 (⟨2111527,3276800,by decide,by decide⟩ : ℚ) (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5407_0_0v (fun _ => activeSpan128) n5407_0_0t6
private theorem n5407_0_0j7 : SpanFeatureComponent (atomOwner ⟨5407,by decide⟩) 128 (⟨2111527,3276800,by decide,by decide⟩ : ℚ) (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5407_0_0v (by simp) n5407_0_0t7
private theorem n5407_0_0j8 : SpanFeatureComponent (atomOwner ⟨5407,by decide⟩) 128 (⟨2111527,3276800,by decide,by decide⟩ : ℚ) (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5407_0_0v (by simp) n5407_0_0t8
private theorem n5407_0_0j9 : SpanFeatureComponent (atomOwner ⟨5407,by decide⟩) 128 (⟨2111527,3276800,by decide,by decide⟩ : ℚ) (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5407_0_0v (by simp) n5407_0_0t9
private theorem n5407_0_0j4 : SpanFeatureComponent (atomOwner ⟨5407,by decide⟩) 128 (⟨2111527,3276800,by decide,by decide⟩ : ℚ) (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5407_valid endpointValue5408_valid endpointPass5407_4
private theorem n5407_0_0j10 : SpanFeatureComponent (atomOwner ⟨5407,by decide⟩) 128 (⟨2111527,3276800,by decide,by decide⟩ : ℚ) (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5407_valid endpointValue5408_valid endpointPass5407_10
theorem atomReplay5407 : Numerics.SpanFeatureBounds (atomOwner ⟨5407,by decide⟩) (atomSpan ⟨5407,by decide⟩) (atomLeft ⟨5407,by decide⟩) (atomRight ⟨5407,by decide⟩) := by
  have hs : atomSpan ⟨5407,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5407,by decide⟩ = (⟨2111527,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5407,by decide⟩ = (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5407_0_0j0
  · exact n5407_0_0j1
  · exact n5407_0_0j2
  · exact n5407_0_0j3
  · exact n5407_0_0j4
  · exact n5407_0_0j5
  · exact n5407_0_0j6
  · exact n5407_0_0j7
  · exact n5407_0_0j8
  · exact n5407_0_0j9
  · exact n5407_0_0j10

theorem replayPart168 : CoversIndices AtomReplayed 5376 5408 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5376 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5376
  · intro h
    exact atomReplay5377
  · intro h
    exact atomReplay5378
  · intro h
    exact atomReplay5379
  · intro h
    exact atomReplay5380
  · intro h
    exact atomReplay5381
  · intro h
    exact atomReplay5382
  · intro h
    exact atomReplay5383
  · intro h
    exact atomReplay5384
  · intro h
    exact atomReplay5385
  · intro h
    exact atomReplay5386
  · intro h
    exact atomReplay5387
  · intro h
    exact atomReplay5388
  · intro h
    exact atomReplay5389
  · intro h
    exact atomReplay5390
  · intro h
    exact atomReplay5391
  · intro h
    exact atomReplay5392
  · intro h
    exact atomReplay5393
  · intro h
    exact atomReplay5394
  · intro h
    exact atomReplay5395
  · intro h
    exact atomReplay5396
  · intro h
    exact atomReplay5397
  · intro h
    exact atomReplay5398
  · intro h
    exact atomReplay5399
  · intro h
    exact atomReplay5400
  · intro h
    exact atomReplay5401
  · intro h
    exact atomReplay5402
  · intro h
    exact atomReplay5403
  · intro h
    exact atomReplay5404
  · intro h
    exact atomReplay5405
  · intro h
    exact atomReplay5406
  · intro h
    exact atomReplay5407
end Frankl.CertificateFeature
